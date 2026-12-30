import Order.TraceCover

noncomputable section
open Real
namespace Orient.Vib.Pinned.Net

def boundedPrice (D K : ℝ) := 8*D*(1+2*D)^2*K

theorem bounded_price {D K t z : ℝ} (hd : 1 ≤ D) (hk : 0 ≤ K) (ht : 0 < t)
    {k : ℕ} (size : (16:ℝ)^k ≤ D)
    (h₁ : z ≤ K) (h₂ : 4 ≤ t → z ≤ K/(t*√t)) :
    z ≤ price (boundedPrice D K) t k := by
  let r := (16:ℝ)^k
  have hr : 0 < r := zero_lt_one.trans_le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 16))
  have dp := zero_lt_one.trans_le hd
  have eq : price (boundedPrice D K) t k =
      boundedPrice D K / (4*r*√t*(1+r*√t)^(3/2:ℝ)) := by
    change boundedPrice D K / r^2 * rate r t = _
    rw [rate, Real.rpow_neg (by positivity)]
    field_simp
  obtain ⟨s, hs, root, hz⟩ : ∃ s : ℝ, 1 ≤ s ∧ √t ≤ 2*s ∧ z ≤ K/s^3 := by
    rcases le_total t 4 with small | big
    · refine ⟨1, le_rfl, Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [small]⟩, ?_⟩
      simpa using h₁
    · refine ⟨√t, Real.one_le_sqrt.mpr (by linarith only [big]),
        by linarith only [Real.sqrt_nonneg t], ?_⟩
      rw [pow_succ, Real.sq_sqrt ht.le]
      exact h₂ big
  have sp := zero_lt_one.trans_le hs
  have rs : r*√t ≤ D*(2*s) := mul_le_mul size root (Real.sqrt_nonneg _) dp.le
  have power : (1+r*√t)^(3/2:ℝ) ≤ ((1+2*D)*s)^2 := by
    calc
      _ ≤ (1+r*√t)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le
        (le_add_of_nonneg_right (by positivity)) (by norm_num)
      _ = (1+r*√t)^2 := Real.rpow_two _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith only [hs, rs]) 2
  refine hz.trans ?_
  rw [eq, le_div_iff₀ (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ ≤ K * (4*D*(2*s)*((1+2*D)*s)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (by linarith only [rs]) power
        (by positivity) (by positivity)) hk
    _ = _ := by unfold boundedPrice; ring

end Orient.Vib.Pinned.Net
