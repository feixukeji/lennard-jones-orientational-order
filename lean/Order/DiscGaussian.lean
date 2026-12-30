import Order.TraceCover

noncomputable section
open LJ Real Finset MeasureTheory
namespace Orient.Vib.Mod

def discWeight (t : ℝ) (x : Plane) :=
  if ‖x‖ ≤ 1 then exp (-t*‖x‖^2) else 0

lemma disc_integrable {t : ℝ} (ht : 0 < t) : Integrable (discWeight t) := by
  have m : MeasurableSet {x : Plane | ‖x‖ ≤ 1} :=
    measurableSet_le measurable_norm measurable_const
  refine ((gauss_plane ht).indicator m).congr (.of_forall fun x => ?_)
  by_cases hx : ‖x‖ ≤ 1 <;> simp [discWeight,Set.indicator,hx]

theorem disc_gaussian {t : ℝ} (ht : 4 ≤ t) :
    π/(t+8) ≤ ∫ x : Plane, discWeight t x := by
  have pos : 0 < t := by linarith
  have half := half_pos pos
  have gauss {s : ℝ} (hs : 0 < s) :
      (∫ x : Plane, exp (-s*‖x‖^2)) = π/s := by
    simpa using GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Plane) hs
  have bound (x : Plane) : exp (-t*‖x‖^2) ≤
      discWeight t x + exp (-(t/2)) * exp (-(t/2)*‖x‖^2) := by
    unfold discWeight
    split
    · exact le_add_of_nonneg_right (by positivity)
    next outside =>
      have hx : 1 ≤ ‖x‖^2 := one_le_pow₀ (not_le.mp outside).le
      rw [zero_add,← exp_add,exp_le_exp]
      linarith only [le_mul_of_one_le_right pos.le hx]
  have tail := (gauss_plane half).const_mul (exp (-(t/2)))
  have total := integral_mono (gauss_plane pos) ((disc_integrable pos).add tail) bound
  rw [integral_add' (disc_integrable pos) tail,integral_const_mul,gauss pos,gauss half] at total
  have decay : 2*exp (-(t/2)) ≤ 8/(t+8) := by
    rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by positivity)]
    linarith only [ht,Real.add_one_le_exp (t/2)]
  have loss : exp (-(t/2)) * (π/(t/2)) ≤ π/t - π/(t+8) := by
    calc
      _ = 2*exp (-(t/2)) * (π/t) := by rw [div_div_eq_mul_div]; ring
      _ ≤ 8/(t+8) * (π/t) := mul_le_mul_of_nonneg_right decay (by positivity)
      _ = π/t - π/(t+8) := by field_simp; ring
  linarith only [total,loss]

end Orient.Vib.Mod
