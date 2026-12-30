import Order.Collar

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete FinVol Cpl

def margin (M j : ℕ) := patchSize M / 2 - patchSize M / 2^(j+1)

theorem collar_scales {M : ℕ} (hm : 16^6 ≤ M) :
    ∃ p : ℕ, p = max 12 (Nat.log 16 M) ∧ 12 ≤ p ∧ (M:ℝ)^2 ≤ growth^p ∧
      margin M 0 = 0 ∧ (∀ j, 2*margin M j ≤ patchSize M) ∧
      ∀ j < p, let a := margin M j
        let b := margin M (j+1)
        a < b ∧ (M:ℝ) ≤ 1024*2^j*((b:ℝ)-a) := by
  let p := max 12 (Nat.log 16 M)
  have depth : 6 ≤ Nat.log 16 M := Nat.le_log_of_pow_le (by decide) hm
  have upper : (M : ℝ) ≤ 256 * patchSize M := by
    exact_mod_cast (scale_bounds (M := M) (by omega)).2.1
  refine ⟨p, rfl, le_max_left _ _, ?_, by simp [margin], ?_, ?_⟩
  · have size : (M : ℝ) ≤ 16^(Nat.log 16 M + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 16) M).le
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) size 2).trans ?_
    rw [growth, show (16 : ℝ) = 4^2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by unfold p; omega)
  · intro j
    unfold margin
    exact (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)).trans (Nat.mul_div_le _ _)
  intro j hj a b
  have dvd : 2^(j+2) ∣ patchSize M := by
    rw [patchSize, show (16 : ℕ) = 2^4 by decide, ← pow_mul]
    apply pow_dvd_pow
    unfold p at hj
    unfold rootLevel
    omega
  obtain ⟨d, eq⟩ := dvd
  have pos : 0 < d := by
    by_contra! zero
    exact (size_pos M).ne' (by rw [eq, Nat.eq_zero_of_le_zero zero, mul_zero])
  have first : patchSize M / 2^(j+1) = 2*d := by
    rw [eq, pow_succ _ (j+1), mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
  have second : patchSize M / 2^(j+2) = d := by
    rw [eq, Nat.mul_div_cancel_left _ (by positivity)]
  have room : 2*d ≤ patchSize M / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide), eq, show 2*d*2 = 2^2*d by ring]
    exact Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide) (by omega))
  have gap : b = a + d := by
    unfold a b margin
    rw [first, second]
    omega
  refine ⟨by omega, upper.trans_eq ?_⟩
  rw [gap, eq]
  push_cast
  rw [pow_add]
  ring

end Orient.Vib.Block
