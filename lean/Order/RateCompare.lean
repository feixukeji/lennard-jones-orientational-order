import Order.MassLength
import Order.TraceResolution

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Pinned.Net

private lemma price_lower {B t x : ℝ} (hb : 0 ≤ B) (ht : 0 < t) (k : ℕ)
    (hx : 1 ≤ x) (hy : √t*16^k ≤ x) :
    4*B/(√t*16^k*(x*√x)) ≤ price (64*B) t k := by
  let y := √t*16^k
  have yp : 0 < y := by unfold y; positivity
  have xp := zero_lt_one.trans_le hx
  have eq : price (64*B) t k = 64*B/(4*y*(1+y)^(3/2:ℝ)) := by
    unfold price rate y
    rw [mul_comm (√t) ((16:ℝ)^k), Real.rpow_neg (by positivity)]
    field_simp
  have side : 1+y ≤ 2*x := by rw [two_mul]; exact add_le_add hx hy
  have root : √(1+y) ≤ 2*√x := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt xp.le]
    linarith only [side, xp]
  have power : (1+y)^(3/2:ℝ) ≤ 4*(x*√x) := by
    rw [show (3/2:ℝ) = 1+1/2 by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    exact (mul_le_mul side root (by positivity) (by positivity)).trans_eq (by ring)
  rw [eq]
  calc
    _ = 64*B/(4*y*(4*(x*√x))) := by
      change 4*B/(y*(x*√x)) = _
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left power (by positivity))

lemma high_rate {B t : ℝ} (hb : 0 ≤ B) (ht : 0 < t) (k : ℕ)
    (large : 1 ≤ √(2*t)*(16^(k+1))) :
    B/(Cpl.factor (16^(k+1)) (√(2*t)))^5 ≤ price (64*B) t k := by
  let x := √(2*t)*16^(k+1)
  have xp : 0 < x := zero_lt_one.trans_le large
  have yx : √t*16^k ≤ x := mul_le_mul (Real.sqrt_le_sqrt (by linarith only [ht]))
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) (by positivity) (by positivity)
  have factor : (Cpl.factor (16^(k+1)) (√(2*t)))^5 = x*(x*√x) := by
    rw [Cpl.factor, max_eq_right large]
    change (√x)^5 = _
    rw [show (√x)^5 = ((√x)^2)^2*√x by ring, Real.sq_sqrt xp.le]
    ring
  rw [factor]
  refine le_trans ?_ (price_lower hb ht k large yx)
  exact (div_le_div_of_nonneg_left hb (by positivity)
    (mul_le_mul_of_nonneg_right yx (by positivity : 0 ≤ x*√x))).trans
    (div_le_div_of_nonneg_right (by linarith only [hb]) (by positivity))

lemma low_rate {B t : ℝ} (hb : 0 ≤ B) (ht : 0 < t) (k : ℕ)
    (small : √(2*t)*(16^(k+1)) < 1) :
    B/(√(2*t)*16^k) + B ≤ price (64*B) t k := by
  have le : √t*16^k ≤ √(2*t)*16^k :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith only [ht])) (by positivity)
  have tiny : √t*16^k ≤ 1 := le.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) (Real.sqrt_nonneg _)).trans small.le)
  have lower := price_lower hb ht k le_rfl tiny
  rw [Real.sqrt_one, one_mul, mul_one] at lower
  have pos : 0 < √t*16^k := by positivity
  have first := div_le_div_of_nonneg_left hb pos le
  have second : B ≤ B/(√t*16^k) := (le_div_iff₀ pos).mpr (mul_le_of_le_one_right hb tiny)
  refine le_trans ?_ lower
  rw [mul_div_assoc]
  linarith only [first, second, hb]

end Orient.Vib.Pinned.Net
