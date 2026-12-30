import Orient.Vib.Mod.Fibers
import Mathlib.Analysis.InnerProductSpace.Dual

/-! The rank-independent wall moment with only the energy, centering,
one-wall convexity and a deterministic dual inequality as inputs. -/
noncomputable section
open MeasureTheory Real Set Orient.Vib.FinVol Orient.Vib.Cpl
open scoped RealInnerProductSpace
namespace Orient.Vib.Mod

theorem wall_moment (tr : MidpointTransport) (bl : BrascampLieb) {p : ℕ} (hp : p ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ {d : ℕ} {K : Vec d → ℝ} {P : Measure (Vec d)}
      {L : Vec d →L[ℝ] Vec 4} {c b : ℝ},
      SmoothEnergy K → Boltzmann K P →
      (∀ v, (∫ z, ⟪v,z⟫ ∂P) = 0) →
      ConvexOn ℝ univ (fun z => K z - penalty c (L z)) →
      c ∈ Ioo (3/4:ℝ) 1 → 0 ≤ b →
      (∀ x v, ‖L v‖^2 ≤ b*D₂ K x v v) →
      Budget P (fun u => Radial.strength c ‖L u‖ ^ p) (A*exp (-1/(288*b))) := by
  obtain ⟨A,hA,H⟩ := force_moment tr bl p hp
  refine ⟨A,hA,?_⟩
  intro d K P L c b hk hP mean hc j hb dual
  obtain ⟨k,hd,n,e,hi,h⟩ := split L
  have eq (z) : ‖imageMap e z‖ = ‖L z‖ := by
    obtain ⟨y,rfl⟩ := e.surjective z
    rw [image_apply,h]
  have center (f : Vec d →L[ℝ] ℝ) : (∫ z, f z ∂P) = 0 := by
    simpa only [InnerProductSpace.toDual_symm_apply] using
      mean ((InnerProductSpace.toDual ℝ (Vec d)).symm f)
  have cv : ConvexOn ℝ univ (fun z => K z - penalty c (imageMap e z)) := by
    simp only [penalty,eq]
    exact hc
  obtain ⟨q⟩ := chart_of_split e hi hd hk hP center cv
  have hv (i : Fin k) (x v : Vec d) : (coord (imageMap e) i v)^2 ≤ b*D₂ K x v v := by
    refine le_trans ?_ (dual x v)
    rw [← eq,← sq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (imageMap e v) i) _
  simpa only [eq] using H q hk hP j.1 j.2 hb hv

variable {M k : ℕ} {a : Params} {U : Correction} {x c C t : ℝ}

def wallOp (a : Params) (j : Idx M k) :=
  (argument a j).comp (pack M).symm.toContinuousLinearMap

lemma Valid.removed (h : Valid a U x c C M) (n : ℕ) (ht : 0 < t) (b : ℝ) (j : Idx M k) :
    ConvexOn ℝ univ (fun z => potential a U k x n t b z -
      penalty (Radial.join n) (wallOp a j z)) := by
  let f := fun z => single a n j ((pack M).symm z)
  have s : ContDiff ℝ 2 f := (single_smooth a n j).comp (pack M).symm.contDiff
  change ConvexOn ℝ univ (fun z => potential a U k x n t b z - f z)
  apply convex ((h.smooth _ _ _ _).sub s)
  intro z v
  rw [hess_sub (h.smooth _ _ _ _) s,h.hessian]
  have e : D₂ f z v v = D₂ (single a n j) ((pack M).symm z) ((pack M).symm v)
      ((pack M).symm v) := hess_comp (single_smooth a n j) (pack M).symm.toContinuousLinearMap z v
  rw [e]
  have hi := (mul_nonneg h.forms.lo.le (edges_nn _)).trans
    (h.forms.bound ((pack M).symm z) ((pack M).symm v)).1
  linarith [remove_one h.base n j ((pack M).symm z) ((pack M).symm v),
    show 0 ≤ 2*t*‖v‖^2 by positivity]

theorem torus_moment (tr : MidpointTransport) (bl : BrascampLieb) {p : ℕ} (hp : p ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ {M k : ℕ} {a : Params} {U : Correction} {x c C t b : ℝ},
      Valid a U x c C M → 0 < t → 0 ≤ b → ∀ n (j : Idx M k),
      (∀ v, ‖argument a j v‖^2 ≤ b*(c*edges v)) →
      Budget (measure (regularBase a U k x n) t)
        (fun z => Radial.strength (Radial.join n) ‖wallOp a j z‖ ^ p)
        (A*exp (-1/(288*b))) := by
  obtain ⟨A,hA,H⟩ := wall_moment tr bl hp
  refine ⟨A,hA,?_⟩
  intro M k a U x c C t b h ht hb n j q
  refine H (h.energy k n ht 0) (h.gibbs k n ht 0) (Mod.mean (h.homogeneous k n) ht)
    (h.removed n ht 0 j) (Radial.join_mem n) hb ?_
  intro z v
  exact (q ((pack M).symm v)).trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (by positivity)).trans (h.lower k n t 0 z v)) hb)

end Orient.Vib.Mod
