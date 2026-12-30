import Order.CollarBounds

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Block
open Cpl

theorem long_scale {M j : ℕ} {r m L : ℝ} (hm : 0 < M) (pr : 1 ≤ r)
    (hl : 1 ≤ L) (gap : (M:ℝ) ≤ L*2^j*r) :
    ((M:ℝ)^2/(r^5*√r)) / weight M m ≤
      L^6*64^j*decay M (Cpl.factor M m) := by
  have mp : 0 < (M : ℝ) := Nat.cast_pos.mpr hm
  have rp := zero_lt_one.trans_le pr
  have lp := zero_lt_one.trans_le hl
  have fp := zero_lt_one.trans_le (factor_ge M m)
  have scale : weight M m = (Cpl.factor M m)^4 / (M : ℝ)^2 := by
    rw [weight, Cpl.factor, show (4 : ℕ) = 2*2 by rfl, pow_mul,
      Real.sq_sqrt (zero_le_one.trans (le_max_left ..))]
  have large : 1 ≤ L * 2^j := one_le_mul_of_one_le_of_one_le hl (one_le_pow₀ (by norm_num))
  have root : √(M : ℝ) ≤ L * 2^j * √r := by
    refine (Real.sqrt_le_sqrt gap).trans ?_
    rw [Real.sqrt_mul (zero_le_one.trans large)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (.inr large)) (Real.sqrt_nonneg _)
  have size : (M : ℝ)^5 * √(M : ℝ) ≤ L^6 * 64^j * r^5 * √r := by
    refine (mul_le_mul (pow_le_pow_left₀ mp.le gap 5) root (Real.sqrt_nonneg _)
      (by positivity)).trans_eq ?_
    rw [show (64 : ℝ) = 2^6 by norm_num, ← pow_right_comm (2 : ℝ) j 6]
    ring
  rw [scale, decay]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
    (by positivity))
  field_simp
  linarith only [size]

end Orient.Vib.Block
