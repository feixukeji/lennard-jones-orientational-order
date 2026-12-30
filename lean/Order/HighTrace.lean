import Order.TraceCover

noncomputable section
open LJ Real Finset MeasureTheory
namespace Orient.Vib

variable {M : ℕ} {w : Field M → ℝ} {t R : ℝ}

lemma Weight.gaussian_free (hw : Weight w) (hm : 0 < M) (ht : 0 < t) :
    freeLog w t ≤ log (π/t) := by
  have plane : (∫ z : Plane, exp (-t*‖z‖^2)) = π/t := by
    simpa using GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Plane) ht
  have full : (∫ u : Field M, exp (-t*squares u)) = (π/t)^(M^2) := by
    have h := integral_fintype_prod_eq_prod (μ := fun _ : Sites M => volume)
      (fun _ (z : Plane) => exp (-t*‖z‖^2))
    simp only [plane,prod_const,card_univ,Fintype.card_prod,Fintype.card_fin] at h
    simp only [squares,mul_sum,Real.exp_sum,pow_two M]
    exact h
  have bound : partition w t ≤ (π/t)^(M^2) := by
    refine (integral_mono (hw.integrable ht) (gauss_field ht M) ?_).trans_eq full
    intro u
    exact mul_le_of_le_one_left (exp_pos _).le (hw.unit u).2
  have h := log_le_log (hw.pos ht) bound
  rw [log_pow,Nat.cast_pow] at h
  rw [freeLog,div_le_iff₀ (by positivity),mul_comm]
  exact h

lemma trace_lower (hw : Weight w) (hm : 0 < M) (ht : 0 < t) (hr : 0 ≤ R)
    (price : log (π/(t+R)) ≤ freeLog w t) :
    1/t - trace w t ≤ (R+1)/(t*√t) := by
  have lower (x : ℝ) (hx : 0 ≤ x) : x-x^2 ≤ log (1+x) := by
    have pos : 0 < 1+x := by positivity
    have h := log_le_sub_one_of_pos (inv_pos.mpr pos)
    rw [log_inv] at h
    have eq : x/(1+x) + (1+x)⁻¹ = 1 := by
      rw [← one_div,← add_div,add_comm x 1,div_self pos.ne']
    refine le_trans (b := x/(1+x)) ((le_div_iff₀ pos).mpr ?_) (by linarith only [h,eq])
    linarith only [pow_nonneg hx 3]
  have split (d : ℝ) (hd : 0 ≤ d) :
      log (π/(t+d)) = log (π/t) - log (1+d/t) := by
    rw [← log_div (by positivity) (by positivity),div_div,mul_add,mul_one,mul_div_cancel₀ _ ht.ne']
  have upper := hw.gaussian_free hm (by positivity : 0 < t+√t)
  have line := hw.supports ht t le_rfl (t+√t) (le_add_of_nonneg_right (sqrt_nonneg _))
  rw [add_sub_cancel_left] at line
  rw [split R hr] at price
  rw [split _ (sqrt_nonneg _)] at upper
  have small := lower (√t/t) (by positivity)
  rw [div_pow,sq_sqrt ht.le,show t/t^2 = 1/t by field_simp] at small
  have error := log_le_sub_one_of_pos (by positivity : 0 < 1+R/t)
  have bound : √t/t - 1/t - R/t ≤ √t * trace w t := by
    linarith only [price,upper,line,small,error]
  rw [← div_div,le_div_iff₀ (sqrt_pos.mpr ht)]
  simp only [div_eq_mul_inv] at bound ⊢
  linarith only [bound]

end Orient.Vib
