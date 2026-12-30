import Orient.Rec.Entropy

noncomputable section
open LJ Real Finset
open scoped Classical ENNReal
namespace Orient.Rec

theorem word_mass {A : ℝ} (f : List Bool → ℝ≥0∞)
    («prefix» : ∀ x, f x ≠ 0 → ∀ y, f y ≠ 0 → x <+: y → x = y)
    (price : ∀ x, f x ≤ ENNReal.ofReal (exp (A-x.length))) :
    ∑' x, f x ≤ ENNReal.ofReal (exp A) := by
  have growth (n : ℕ) : (2:ℝ)^n ≤ exp n := by
    have two : 2 ≤ exp 1 := le_trans (by norm_num) exp_one_gt_d9.le
    simpa only [← exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) two n
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  let T := S.filter fun x => f x ≠ 0
  have hp : ∀ x ∈ T, ∀ y ∈ T, x <+: y → x = y :=
    fun x hx y hy => «prefix» x (mem_filter.mp hx).2 y (mem_filter.mp hy).2
  have keep : ∑ x ∈ T, f x = ∑ x ∈ S, f x := sum_filter_of_ne fun _ _ h => h
  rw [← keep]
  refine (sum_le_sum fun x _ => price x).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_of_le_one_right (exp_pos A).le (kraft hp)))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [exp_sub, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (exp_pos A).le (by positivity) (growth x.length)

end Orient.Rec
