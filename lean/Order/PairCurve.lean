import Order.CurveCost
import Order.RatioPower
import Order.PlaneRay

noncomputable section
open LJ Real Filter Topology
namespace Orient.Vib.Mod
open Concrete Rigid

theorem pair_curve {g : ℝ → ℝ} (sm : ContDiffOn ℝ 2 g (Set.Ioi 0)) :
    ∃ K > 0, ∀ {F : Plane → ℝ} {B : ℝ}, 0 ≤ B → ContDiff ℝ 2 F →
      (∀ q, |F q| ≤ B*‖q‖^2) → (∀ q v, |fderiv ℝ F q v| ≤ B*‖q‖*‖v‖) →
      (∀ q v, |D₂ F q v v| ≤ B*‖v‖^2) →
      ∀ (s : ℝ) (ξ : ℂ) (q v : Plane),
      let D := ‖v‖ + ‖ξ‖*‖q‖
      ∃ d e, Line (fun t : ℝ => g ‖1+t • ξ‖ * F (planeRay s ξ q v t)) d e ∧
        |d| ≤ K*B*s^2*‖q‖*D ∧ |e| ≤ K*B*s^2*D^2 := by
  obtain ⟨K, hK, base, power⟩ := ratio_power sm
  have kp := zero_lt_one.trans_le hK
  refine ⟨6*K, by positivity, ?_⟩
  intro F B hb sf val force hess s ξ q v D
  have nn : 0 ≤ D := by unfold D; positivity
  have rel : ‖ξ‖*‖q‖ ≤ D := le_add_of_nonneg_left (norm_nonneg _)
  have start : ‖planeRay s ξ q v 0‖ ≤ |s| * ‖q‖ := by
    simp [planeRay, norm_smul, Real.norm_eq_abs]
  obtain ⟨f, u, dx, df, speed, acc⟩ := planeRay_derivatives s ξ q v
  obtain ⟨d, e, curve, value, first, second⟩ := curve_cost sf dx df hb (abs_nonneg s)
    (norm_nonneg q) nn (norm_nonneg ξ) val force hess start speed acc rel
  rw [sq_abs] at value first second
  obtain ⟨d₀, e₀, line, left, right⟩ := power ξ
  refine ⟨_, _, line.mul curve, ?_, ?_⟩ <;> simp only [zero_smul, add_zero, norm_one]
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul left value (abs_nonneg _) (by positivity))
      (mul_le_mul base first (abs_nonneg _) kp.le)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right rel (by positivity : 0 ≤ K*B*s^2*‖q‖),
      show 0 ≤ K*B*s^2*‖q‖*D by positivity]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have cross := mul_le_mul (mul_le_mul_of_nonneg_left left (by norm_num : (0:ℝ) ≤ 2))
    first (abs_nonneg _) (by positivity)
  refine (add_le_add (add_le_add (mul_le_mul right value (abs_nonneg _) (by positivity)) cross)
    (mul_le_mul base second (abs_nonneg _) kp.le)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right rel (by positivity : 0 ≤ K*B*s^2*D),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) rel 2)
      (by positivity : 0 ≤ K*B*s^2)]

end Orient.Vib.Mod
