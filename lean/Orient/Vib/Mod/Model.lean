import Orient.Vib.Mod.Origin
import Orient.Vib.Mod.Walls
import Orient.Vib.Mod.Euclidean
import Orient.Vib.Fin.Responses

/-! The complete regularized Gibbs law used in the trace and response
estimates. The additive normalization is allowed to depend on spacing. -/
noncomputable section
open LJ MeasureTheory Real Set Finset Orient.Concrete Orient.Vib.FinVol Orient.Vib.Cpl
open scoped RealInnerProductSpace ENNReal
namespace Orient.Vib.Mod

variable {M : ℕ} {a : Params} {U : Correction} {x c C t : ℝ}

lemma edges_bound (u : Field M) : edges u ≤ 12*squares u := by
  have q (v : Lattice) : (∑ i, ‖periodic u i v-u i‖^2) ≤ 4*squares u := by
    by_cases h : 0 < M
    · have e : ∑ i, ‖periodic u i v‖^2 = squares u := by
        simp only [reindex h]
        exact Equiv.sum_comp (translation h v) (fun i => ‖u i‖^2)
      refine le_trans (b := ∑ i, (2*‖periodic u i v‖^2+2*‖u i‖^2)) ?_ ?_
      · refine sum_le_sum fun i _ => ?_
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
        nlinarith [sq_nonneg (‖periodic u i v‖-‖u i‖)]
      rw [sum_add_distrib,← mul_sum,← mul_sum,e]
      unfold squares; ring_nf; exact le_rfl
    have e : M = 0 := by omega
    subst M; simp [squares]
  unfold edges orbit
  linarith [q e,q (R e),q (R (R e))]

def potential (a : Params) (U : Correction) (k : ℕ) (x : ℝ) (n : ℕ) (t b : ℝ)
    (z : Vec (dim M)) :=
  continued a U k x n ((pack M).symm z) + t*‖z‖^2 - b

structure Valid (a : Params) (U : Correction) (x c C : ℝ) (M : ℕ) : Prop where
  margin : Margin a x
  reg : ∃ L, Regular a.η L U
  base : 0 < a.b
  forms : Forms a U x c C M

namespace Valid
variable (p : Valid a U x c C M)
include p

lemma homogeneous (k n : ℕ) : Homogeneous (regularBase a U k x n (M := M)) :=
  regular_homogeneous p.margin p.reg.choose_spec k n M

lemma smooth (k n : ℕ) (t b : ℝ) :
    ContDiff ℝ 2 (potential a U k x n t b (M := M)) :=
  (((continued_smooth p.margin p.reg.choose_spec n k).comp
    (pack M).symm.contDiff).add (contDiff_const.mul (contDiff_id.norm_sq ℝ))).sub contDiff_const

lemma hessian (k n : ℕ) (t b : ℝ) (z v : Vec (dim M)) :
    let u := (pack M).symm z
    let w := (pack M).symm v
    D₂ (potential a U k x n t b) z v v =
      D₂ (smoothEnergy a U x) u w w + D₂ (active a n k) u w w + 2*t*‖v‖^2 := by
  intro u w
  have d := continued_smooth (M := M) p.margin p.reg.choose_spec n k
  have g := Line.along (d.contDiffAt (x := u)) w
  have h := (g.add ((square_line z v).scale t)).sub (Line.const b)
  have e : (fun r : ℝ => potential a U k x n t b (z+r • v)) =
      fun r : ℝ => continued a U k x n (u+r • w) + t*‖z+r • v‖^2 - b := by
    simp only [potential,map_add,map_smul,u,w]
  have s := Line.along ((p.smooth k n t b).contDiffAt (x := z)) v
  rw [s.second.unique (h.congr (Filter.EventuallyEq.of_eq e)).second,sub_zero]
  have m := (smooth_energy p.margin p.reg.choose_spec M).of_le (m := 2) (by norm_num)
  unfold continued
  rw [hess_add m (active_smooth _ _ _)]
  ring

theorem lower (k n : ℕ) (t b : ℝ) (z v : Vec (dim M)) :
    c*edges ((pack M).symm v) + 2*t*‖v‖^2 ≤ D₂ (potential a U k x n t b) z v v := by
  rw [p.hessian]
  have h := (active_bounds p.base n k M).choose_spec.2 ((pack M).symm z) ((pack M).symm v)
  exact add_le_add (le_add_of_le_of_nonneg (p.forms.bound _ _).1 h.1) le_rfl

theorem energy (k n : ℕ) (ht : 0 < t) (b : ℝ) :
    SmoothEnergy (potential a U k x n t b (M := M)) := by
  obtain ⟨K,hK,g⟩ := active_bounds p.base n k M
  refine ⟨p.smooth k n t b,2*t,C*12+K+2*t,by positivity,fun z v => ⟨?_,?_⟩⟩
  · exact (le_add_of_nonneg_left (mul_nonneg p.forms.lo.le (edges_nn _))).trans (p.lower _ _ _ _ _ _)
  rw [p.hessian]
  let w := (pack M).symm v
  let u := (pack M).symm z
  have e := (p.forms.bound u w).2.trans (mul_le_mul_of_nonneg_left (edges_bound w) p.forms.hi.le)
  have f := (g u w).2.trans (mul_le_mul_of_nonneg_left (field_le w) hK)
  have d : squares w = ‖v‖^2 := unpack_sq v
  rw [d] at e f
  linarith only [e,f]

lemma gibbs_eq (k n : ℕ) (ht : 0 < t) (b : ℝ) :
    let w := regularBase a U k x n (M := M)
    measure w t = volume.withDensity
      (fun z => ENNReal.ofReal (law (potential a U k x n t b) (partition w t*exp b) z)) := by
  intro w
  unfold measure
  congr 1
  funext z
  unfold law potential weighted w
  rw [p.forms.regular_eq p.margin p.reg.choose_spec,unpack_sq,← exp_add,
    neg_sub,sub_eq_add_neg,neg_add_rev]
  congr 1
  have h := (p.homogeneous k n).pos ht
  field_simp
  rw [← exp_add]
  congr 1
  ring

lemma gibbs (k n : ℕ) (ht : 0 < t) (b : ℝ) :
    Boltzmann (potential a U k x n t b) (measure (regularBase a U k x n (M := M)) t) :=
  ⟨probability (p.homogeneous k n).toWeight ht,_,mul_pos ((p.homogeneous k n).pos ht)
    (exp_pos _),p.gibbs_eq k n ht b⟩

def chart (k n : ℕ) (ht : 0 < t) {d : ℕ} (A : Vec d →ₗᵢ[ℝ] Vec (dim M)) :
    Law (dim M) d where
  K := potential a U k x n t 0
  P := measure (regularBase a U k x n) t
  A := A
  smooth := p.energy k n ht 0
  gibbs := p.gibbs k n ht 0
  mean v := Mod.mean (p.homogeneous k n) ht (A v)

def ensemble (k n : ℕ) (ht : 0 < t) (b : ℝ) (score : Vec (dim M) → ℝ)
    (hi : Integrable score (measure (regularBase a U k x n) t)) : Ensemble (dim M) where
  K := potential a U k x n t b
  smooth := p.energy k n ht b
  Z := partition (regularBase a U k x n (M := M)) t * exp b
  pos := mul_pos ((p.homogeneous k n).pos ht) (exp_pos _)
  P := measure (regularBase a U k x n) t
  prob := probability (p.homogeneous k n).toWeight ht
  law_eq := p.gibbs_eq k n ht b
  score := score
  int := hi

end Valid
end Orient.Vib.Mod
