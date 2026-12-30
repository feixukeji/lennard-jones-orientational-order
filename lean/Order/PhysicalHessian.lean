import Order.WallScore

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q c C t : ℝ} {G : Net b p y l q}
    {H : b.Space → ℝ}

lemma physical_support (bound : G.bounds true c C H) (hc : 0 < c) (hC : 0 < C)
    (A : Frames b) (ht : 0 < t) (x z : InputVec b) :
    let f := massive (H ∘ axesBack A) t
    f x + fderiv ℝ f x z + G.physicalCost A c t z ≤ f (x+z) := by
  intro f
  obtain ⟨smooth, M, hess⟩ := Net.bounded bound hc hC (axesBack A)
  have reg : SmoothEnergy f := massive_smooth smooth (M := M) (fun u v =>
    ⟨(mul_nonneg hc.le (G.gradient_nn _ _)).trans (hess u v).1, (hess u v).2⟩) ht
  have mass : ContDiff ℝ 2 (fun u : InputVec b => t*‖u‖^2) :=
    contDiff_const.mul (contDiff_id.norm_sq ℝ)
  have lower (u : InputVec b) : 2 * G.physicalCost A c t z ≤ Mod.D₂ f u z z := by
    unfold f massive physicalCost
    rw [Mod.hess_add smooth mass, (Mod.Line.along (mass.contDiffAt (x := u)) z).second.unique
      ((Mod.square_line u z).scale t).second]
    linarith only [(hess u z).1]
  simpa only [mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using
    Mod.support_lower reg.1 x z lower

lemma physicalCost_pos (hc : 0 < c) (ht : 0 < t) (A : Frames b) (z : InputVec b) :
    0 ≤ G.physicalCost A c t z := by
  exact add_nonneg (mul_nonneg (half_pos hc).le (G.gradient_nn _ _))
    (mul_nonneg ht.le (sq_nonneg _))

end Orient.Vib.Pinned.Net
