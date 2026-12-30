import Orient.Swap.Step
import Orient.Vib.Mod.Line

/-! A version of the flat cutoff estimate with a positive floor.
The floor will be the reciprocal of the number of pair factors. -/
noncomputable section
open LJ Real
namespace Orient.Vib.Mod

private lemma log_floor_bound (m : ℕ) {N t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1+|log t|)^m*t ≤ (exp 1 * m.factorial) * (1+log N)^m * (t+N⁻¹) := by
  have hp := zero_lt_one.trans_le hN
  have hn := log_nonneg hN
  rcases ht.eq_or_lt with rfl | hpos
  · rw [mul_zero]
    positivity
  -- Below the floor, exp v exactly compensates for the factor t.
  let v := max 0 (-log t - log N)
  have hv : 0 ≤ v := le_max_left _ _
  have decay : exp v * t ≤ t+N⁻¹ := by
    unfold v
    rcases max_choice 0 (-log t - log N) with e | e
    · rw [e,exp_zero,one_mul]
      exact le_add_of_nonneg_right (inv_nonneg.mpr hp.le)
    rw [e,exp_sub,exp_neg,exp_log hpos,exp_log hp,div_mul_eq_mul_div,
      inv_mul_cancel₀ hpos.ne',one_div]
    exact le_add_of_nonneg_left ht
  have split_log : 1+|log t| ≤ (1+log N)*(1+v) := by
    rw [abs_of_nonpos (log_nonpos ht ht')]
    linarith only [show -log t - log N ≤ v from le_max_right _ _,mul_nonneg hn hv]
  have poly := pow_div_factorial_le_exp (1+v) (by positivity) m
  rw [div_le_iff₀ (by positivity),exp_add] at poly
  calc
    _ ≤ ((1+log N)*(1+v))^m*t :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) split_log m) ht
    _ ≤ (1+log N)^m * (exp 1 * exp v * m.factorial) * t := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left poly (by positivity)) ht
    _ = (exp 1 * m.factorial) * (1+log N)^m * (exp v * t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left decay (by positivity)

theorem flat_step (n : ℕ) : ∃ (K : ℝ) (m : ℕ), 1 ≤ K ∧
    ∀ (N : ℝ), 1 ≤ N → ∀ x : ℝ,
      |iteratedDeriv n step01 x| ≤
        K * (1+log N)^m * (step01 x + N⁻¹) := by
  obtain ⟨A,m,ha,h⟩ := Swap.step_relative n
  let K := A * (exp 1 * m.factorial)
  refine ⟨max 1 K,m,le_max_left _ _,fun N hN x => ?_⟩
  obtain ⟨ht,ht'⟩ := Swap.step_range x
  have hn := log_nonneg hN
  have hp := zero_lt_one.trans_le hN
  refine (h x).trans ?_
  rw [mul_assoc A]
  refine (mul_le_mul_of_nonneg_left (log_floor_bound m hN ht ht') ha).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 K) (by positivity)) (by positivity)

end Orient.Vib.Mod
