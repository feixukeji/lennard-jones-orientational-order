import Order.MovingPair
import Order.PairRegular
import Order.OffsetResponse

noncomputable section
open LJ Real Filter Topology
namespace Orient.Vib.Mod
open Concrete

theorem pair_jet (w : Window) {r : ℝ} (hr : 0 < r) :
    ∃ A > 0, ∀ᶠ a in table w, ∀ z : Plane, r ≤ ‖z‖ → ∀ q : Plane,
      ContDiffAt ℝ 2 (pairJoint a) (z,q) ∧
      |pair a z q| ≤ A/‖z‖^8*‖q‖^2 ∧
      ∀ u v : Plane, let D := ‖v‖ + ‖u‖/‖z‖*‖q‖
      |fderiv ℝ (pairJoint a) (z,q) (u,v)| ≤ A/‖z‖^8*‖q‖*D ∧
      |D₂ (pairJoint a) (z,q) (u,v) (u,v)| ≤ A/‖z‖^8*D^2 := by
  obtain ⟨A, hA, moving⟩ := moving_pair w hr
  obtain ⟨B, hB, base⟩ := pair_base w hr
  refine ⟨max A B, by positivity, ?_⟩
  filter_upwards [moving, pair_regular w hr, base] with a travel regular fixed
  intro z hz q
  have sm := regular z hz q
  have den : 0 ≤ ‖z‖^8 := by positivity
  refine ⟨sm, (fixed z hz).2.1 q |>.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_max_right A B) den) (sq_nonneg _)), ?_⟩
  intro u v D
  obtain ⟨d, e, jet, first, second⟩ := travel z hz q u v
  have line := Line.along sm (u,v)
  rw [line.first.unique jet.first, line.second.unique jet.second]
  have le := div_le_div_of_nonneg_right (le_max_left A B) den
  have nn : 0 ≤ D := by unfold D; positivity
  exact ⟨first.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right le (norm_nonneg q)) nn),
    second.trans (mul_le_mul_of_nonneg_right le (sq_nonneg D))⟩

lemma pair_gradient (a : Params) {z q : Plane} (sm : ContDiffAt ℝ 2 (pairJoint a) (z,q))
    (v : Plane) :
    fderiv ℝ (pairJoint a) (z,q) (0,v) = fderiv ℝ (pair a z) q v := by
  have embed := hasFDerivAt_prodMk_right (𝕜 := ℝ) z q
  have chain := (sm.differentiableAt (by norm_num)).hasFDerivAt.comp q embed
  exact congrArg (fun L : Plane →L[ℝ] ℝ => L v) chain.fderiv.symm

end Orient.Vib.Mod
