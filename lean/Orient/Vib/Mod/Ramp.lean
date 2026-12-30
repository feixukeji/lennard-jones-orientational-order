import Orient.Vib.Mod.Extra

/-! Adding a finite collection of walls to a smooth Gibbs ensemble.
The lower Hessian bound survives even after deleting one of them. -/
noncomputable section
open LJ Real Finset MeasureTheory Orient.Vib.FinVol
namespace Orient.Vib.Mod

variable {d : ℕ} {ι : Type} {K : Vec d → ℝ}

def fee (n : ℕ) (L : Vec d →L[ℝ] Vec 4) (u : Vec d) :=
  penalty (Radial.join n) (L u)

lemma fee_smooth (n : ℕ) (L : Vec d →L[ℝ] Vec 4) :
    ContDiff ℝ 2 (fee n L) := (penalty_smooth (Radial.join_mem n)).comp L.contDiff

lemma fee_bounds (n : ℕ) (L : Vec d →L[ℝ] Vec 4) (u v : Vec d) :
    D₂ (fee n L) u v v ∈ Set.Icc 0
      ((Radial.curvature (Radial.join_mem n).2).choose * ‖L‖^2 * ‖v‖^2) := by
  let B := (Radial.curvature (Radial.join_mem n).2).choose
  have h := (Radial.curvature (Radial.join_mem n).2).choose_spec
  have b : 0 ≤ B := (h 0).1.trans (h 0).2
  unfold fee
  rw [hess_comp (penalty_smooth (Radial.join_mem n))]
  have q := (penalty_hessian (Radial.join_mem n) h (L u) (L v)).1
  refine ⟨q.1,q.2.trans ?_⟩
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm v) _) b

lemma with_fees (hk : SmoothEnergy K) (n : ℕ) (S : Finset ι)
    (L : ι → Vec d →L[ℝ] Vec 4) :
    let T := fun z => K z + ∑ i ∈ S, fee n (L i) z
    SmoothEnergy T ∧ (∀ z v, D₂ K z v v ≤ D₂ T z v v) ∧
      ∀ j ∈ S, ConvexOn ℝ Set.univ (fun z => T z - fee n (L j) z) := by
  intro T
  have s := ContDiff.sum (s := S) fun i _ => fee_smooth n (L i)
  have r : ContDiff ℝ 2 T := hk.1.add s
  have e (z v) : D₂ T z v v = D₂ K z v v + ∑ i ∈ S, D₂ (fee n (L i)) z v v := by
    unfold T
    rw [hess_add hk.1 s,hess_sum S (fun i => fee n (L i)) (fun i _ => fee_smooth _ _)]
  have p (z v) : D₂ K z v v ≤ D₂ T z v v := by
    rw [e]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => (fee_bounds n (L i) z v).1)
  obtain ⟨a,b,ha,h⟩ := hk.2
  refine ⟨⟨r,a,b+∑ i ∈ S, (Radial.curvature (Radial.join_mem n).2).choose*‖L i‖^2,
    ha,fun z v => ⟨(h z v).1.trans (p z v),?_⟩⟩,p,?_⟩
  · rw [e,add_mul,sum_mul]
    exact add_le_add (h z v).2 (sum_le_sum fun i _ => (fee_bounds n (L i) z v).2)
  intro j hj
  apply convex (r.sub (fee_smooth n (L j)))
  intro z v
  rw [hess_sub r (fee_smooth _ _),e]
  exact sub_nonneg.mpr (le_add_of_nonneg_of_le ((mul_nonneg ha.le (sq_nonneg _)).trans
    (h z v).1) (single_le_sum (fun i _ => (fee_bounds n (L i) z v).1) hj))

variable {M k l : ℕ} {a : Params} {U : Correction} {x c C t : ℝ}

def ramp (a : Params) (U : Correction) (x : ℝ) (n k l : ℕ) (t b s : ℝ)
    (z : Vec (dim M)) :=
  potential a U k x n t b z + ∑ j ∈ later M k l, fee n (s • wallOp a j) z

lemma ramp_eq (a : Params) (U : Correction) (x : ℝ) (n k l : ℕ) (t b s : ℝ)
    (z : Vec (dim M)) :
    ramp a U x n k l t b s z =
      potential a U k x n t b z + extra a n k l s ((pack M).symm z) := rfl

lemma ramp_start (a : Params) (U : Correction) (x : ℝ) (n k l : ℕ) (t b : ℝ) :
    ramp a U x n k l t b 0 (M := M) = potential a U k x n t b := by
  funext z
  rw [ramp_eq,extra_start,add_zero]

lemma ramp_stop (hb : 0 < a.b) (h : k ≤ l) (U : Correction) (x : ℝ) (n : ℕ) (t b : ℝ) :
    ramp a U x n k l t b 1 (M := M) = potential a U l x n t b := by
  funext z
  rw [ramp_eq,extra_eq hb h,one_smul]
  unfold potential continued
  ring

namespace Valid
variable (p : Valid a U x c C M)
include p

lemma ramp_props (n k l : ℕ) (ht : 0 < t) (b s : ℝ) :
    let T := ramp a U x n k l t b s (M := M)
    SmoothEnergy T ∧
    (∀ z v, c * edges ((pack M).symm v) ≤ D₂ T z v v) ∧
    ∀ j ∈ later M k l, ConvexOn ℝ Set.univ (fun z => T z - fee n (s • wallOp a j) z) := by
  obtain ⟨h,g,w⟩ := with_fees (p.energy k n ht b) n (later M k l) (fun j => s • wallOp a j)
  exact ⟨h,fun z v => (le_add_of_nonneg_right (by positivity : 0 ≤ 2*t*‖v‖^2)).trans
    ((p.lower k n t b z v).trans (g z v)),w⟩

lemma ramp_density (n k l : ℕ) (t b s : ℝ) :
    let w := during a U x n k l s (M := M)
    measure w t = volume.withDensity
      (fun z => ENNReal.ofReal (law (ramp a U x n k l t b s) (partition w t*exp b) z)) := by
  intro w
  unfold measure
  congr 1
  funext z
  unfold law weighted
  rw [ramp_eq,potential]
  unfold w during
  rw [p.forms.regular_eq p.margin p.reg.choose_spec,unpack_sq,← exp_add,← exp_add]
  congr 1
  rw [mul_comm (partition _ _) (exp b),div_mul_eq_div_div,← exp_sub]
  congr 2
  ring

def bridge (h : k ≤ l) (n : ℕ) (ht : 0 < t) (b s : ℝ) : Ensemble (dim M) where
  K := ramp a U x n k l t b s
  smooth := (p.ramp_props n k l ht b s).1
  Z := partition (during a U x n k l s (M := M)) t*exp b
  pos := mul_pos ((p.during_homogeneous h n s).pos ht) (exp_pos _)
  P := measure (during a U x n k l s) t
  prob := probability (p.during_homogeneous h n s).toWeight ht
  law_eq := p.ramp_density n k l t b s
  score := 0
  int := integrable_zero _ _ _

end Valid
end Orient.Vib.Mod
