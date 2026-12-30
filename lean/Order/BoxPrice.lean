import Order.ReadBands
import Order.RateCompare

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl Block

variable {k d e N : ℕ} {c t C : ℝ}

lemma scale_exact (k : ℕ) : patchSize (16^(k+1)) = 16^k := by
  unfold patchSize rootLevel
  rw [Nat.log_pow (by decide : 1 < 16),Nat.add_sub_cancel]

def tracePrice (c C : ℝ) := 64 * max (2*meanCost c) (2*traceCost C)

lemma tracePrice_pos (hc : 0 < c) (C : ℝ) : 0 < tracePrice c C :=
  mul_pos (by norm_num) (lt_max_of_lt_left (mul_pos (by norm_num) (meanCost_pos hc)))

lemma box_price (hc : 0 < c) (ht : 0 < t) (k : ℕ) (f : Lattice → Fin N)
    (U : Law d (N*2)) (V : Law e (N*2)) (big : 65536 ≤ C)
    (box : CommonBox U V (region (Block.square (16^k)) f) C (16^(k+1)) (√(2*t)))
    (first : √(2*t)*16^(k+1) < 1 →
      (levels (16^(k+1)) f 0).avg U ≤ 2*meanCost c/(√(2*t)*16^k))
    (dual : ∀ j ≤ rootLevel (16^(k+1)), j ≠ 0 ∨ 1 ≤ √(2*t)*16^(k+1) →
      let B := C*variance (2^j) (Cpl.factor (16^(k+1)) (√(2*t)))
      (levels (16^(k+1)) f j).Dual U B ∧ (levels (16^(k+1)) f j).Dual V B) :
    bandTrace (16^(k+1)) f U - bandTrace (16^(k+1)) f V ≤ price (tracePrice c C) t k := by
  let D := max (2*meanCost c) (2*traceCost C)
  have d₁ : 2*meanCost c ≤ D := le_max_left ..
  have d₂ : 2*traceCost C ≤ D := le_max_right ..
  have dp := (mul_pos (by norm_num : (0:ℝ) < 2) (meanCost_pos hc)).le.trans d₁
  have hm : 16 ≤ 16^(k+1) := Nat.le_self_pow (by omega) _
  have cost := compare_bands hm ht big f U V
    (by rw [scale_exact,Nat.cast_pow,Nat.cast_ofNat]; exact box)
    (H := 2*meanCost c/(√(2*t)*16^k))
    (by rw [Nat.cast_pow,Nat.cast_ofNat]; exact first)
    (by rw [Nat.cast_pow,Nat.cast_ofNat]; exact dual)
  rw [Nat.cast_pow,Nat.cast_ofNat] at cost
  refine cost.trans ?_
  split
  next large =>
    have pos := zero_lt_one.trans_le (factor_ge ((16:ℝ)^(k+1)) (√(2*t)))
    exact (div_le_div_of_nonneg_right d₂ (pow_nonneg pos.le 5)).trans (high_rate dp ht k large)
  next small =>
    exact (add_le_add (div_le_div_of_nonneg_right d₁ (by positivity)) d₂).trans
      (low_rate dp ht k (lt_of_not_ge small))

end Orient.Vib.Pinned.Net
