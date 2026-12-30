import Order.TestWindows

noncomputable section
open LJ Real
namespace Orient.Rec

theorem square_level {n s h : ℕ} (hs : 0 < s) (sn : s ≤ n)
    (hh : 0 < h) (hn : h ≤ n) (hs' : h ≤ 16*s) :
    ∃ k : ℕ, n ≤ 2^k*s ∧ (k:ℝ)+1 ≤ 10*(1+log (relativeSize n h)) := by
  have hn' := hs.trans_le sn
  have hl : 0 ≤ log (relativeSize n h) :=
    log_nonneg ((one_le_div (by positivity : 0 < (h:ℝ))).mpr (Nat.cast_le.mpr hn))
  let k := ⌈4 + 2*log (relativeSize n h)⌉₊
  refine ⟨k, ?_, ?_⟩
  · have scale : (h:ℝ) ≤ 2^4*(s:ℝ) := by
      norm_num
      exact_mod_cast hs'
    have bound := log_le_log (by positivity) scale
    rw [log_mul (by norm_num) (by positivity), log_pow] at bound
    push_cast at bound
    have lower : 1/2 ≤ log 2 := by linarith only [Real.log_two_gt_d9]
    have ceil : 4 + 2*log (relativeSize n h) ≤ (k:ℝ) := Nat.le_ceil _
    have gap : log (relativeSize n h) = log n - log h :=
      log_div (by positivity) (by positivity)
    have cover : (n:ℝ) ≤ 2^k*(s:ℝ) := by
      rw [← log_le_log_iff (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_pow]
      linarith only [bound, gap, mul_le_mul_of_nonneg_left lower hl,
        mul_le_mul_of_nonneg_right ceil (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
    exact_mod_cast cover
  · have upper : (k:ℝ) < 4 + 2*log (relativeSize n h) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith only [upper, hl]

end Orient.Rec
