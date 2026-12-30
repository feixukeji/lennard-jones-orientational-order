import Order.DynamicOffset

noncomputable section
open LJ Real Finset Filter
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {r : Run} {j : ℕ}

lemma test_weight_sum (f : Fin b.free → ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (hn : ∀ i k, 0 ≤ f i k)
    (bound : ∀ k, (∑ i ∈ univ.filter (fun i => deep r j p b y i k), f i k) ≤
      B*((2:ℝ)^k)^3) :
    (∑ w ∈ testsAt r j p b y, (1/16:ℝ)^w.2.1.val * f w.1 w.2.1.val) ≤ 120*B := by
  let S (k : ℕ) := univ.filter fun i => deep r j p b y i k
  have levels : (∑ w ∈ testsAt r j p b y, (1/16:ℝ)^w.2.1.val * f w.1 w.2.1.val) =
      ∑ k ∈ range (r.a.topBit j+1),
        (Fintype.card (Mod.Test k):ℝ) * ((1/16:ℝ)^k * ∑ i ∈ S k, f i k) := by
    rw [testsAt, sum_filter, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_sigma]
    rw [sum_comm, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun k _ => ?_
    simp only [sum_const, nsmul_eq_mul, card_univ]
    rw [← mul_sum, ← sum_filter, ← mul_sum]
  rw [levels]
  calc
    _ ≤ ∑ k ∈ range (r.a.topBit j+1), 60*B*(1/2:ℝ)^k := by
      refine sum_le_sum fun k _ => ?_
      have count : (Fintype.card (Mod.Test k):ℝ) ≤ 60 := by exact_mod_cast Mod.test_count k
      have nn : 0 ≤ ∑ i ∈ S k, f i k := sum_nonneg fun i _ => hn i k
      refine (mul_le_mul count (mul_le_mul_of_nonneg_left (bound k)
        (by positivity : 0 ≤ (1/16:ℝ)^k)) (mul_nonneg (by positivity) nn) (by norm_num)).trans_eq ?_
      rw [pow_right_comm (2:ℝ) k 3, show (1/2:ℝ) = 1/16*2^3 by norm_num, mul_pow]
      ring
    _ ≤ _ := by
      have half : (∑ k ∈ range (r.a.topBit j+1), (1/2:ℝ)^k) ≤ 2 := by
        linarith only [geom_sum_mul_neg (1/2:ℝ) (r.a.topBit j+1),
          pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (r.a.topBit j+1)]
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left half (by positivity : 0 ≤ 60*B)).trans_eq (by ring)

private lemma wall_decay {b r : ℝ} (hb : 0 < b) (hr : 1 ≤ r) (large : 120 ≤ b^2*r)
    (k : ℕ) : exp (-(r*2^k)) * (2:ℝ)^k / b^2 ≤ (1/16:ℝ)^k := by
  have rp := zero_lt_one.trans_le hr
  have pow5 : r ≤ r^5 := by
    simpa only [pow_one] using pow_le_pow_right₀ hr (by decide : 1 ≤ 5)
  have big := large.trans (mul_le_mul_of_nonneg_left pow5 (sq_nonneg b))
  have poly := Real.pow_div_factorial_le_exp (r*2^k) (by positivity) 5
  rw [mul_pow, pow_right_comm (2:ℝ) k 5, show (2:ℝ)^5 = 32 by norm_num,
    show ((5:ℕ).factorial:ℝ) = 120 by norm_num [Nat.factorial]] at poly
  rw [exp_neg, ← div_eq_inv_mul, div_div, one_div_pow,
    div_le_div_iff₀ (by positivity) (by positivity), ← mul_pow, one_mul,
    show (2:ℝ)*16 = 32 by norm_num, mul_comm _ (b^2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left poly (sq_nonneg b))
  rw [← mul_div_assoc, le_div_iff₀ (by norm_num), ← mul_assoc, mul_comm _ (120:ℝ)]
  exact mul_le_mul_of_nonneg_right big (by positivity)

lemma wall_price_table (w : Window) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ a in table w, 1 ≤ a.β ∧ 1 ≤ a.b^2*a.β ∧
      ∀ t ≥ 0, ∀ k : ℕ,
      exp (-((c+t/6)*a.b^2/18432)*a.β*2^k) * (2:ℝ)^k / a.b^2 ≤ (1/16:ℝ)^k := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  filter_upwards [knobs_large (by decide : 9 < 26) 0] with f hf
  let b := (f 9)⁻¹
  let d := c*b^2/18432
  have bp : 0 < b := inv_pos.mpr hf
  have dp : 0 < d := by unfold d; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (1/b^2),
    eventually_ge_atTop (1/d), eventually_ge_atTop (120/(b^2*d))] with β hβ size rate large
  intro _ _
  refine ⟨hβ, (div_le_iff₀' (by positivity : 0 < b^2)).mp size, ?_⟩
  intro t ht k
  have pos := zero_lt_one.trans_le hβ
  have step : d*β ≤ (c+t/6)*b^2/18432*β := by
    unfold d
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have hr := ((div_le_iff₀' dp).mp rate).trans step
  have big : 120 ≤ b^2*((c+t/6)*b^2/18432*β) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left step (sq_nonneg b))
    rw [← mul_assoc]
    exact (div_le_iff₀' (by positivity)).mp large
  rw [neg_mul, neg_mul]
  exact wall_decay bp hr big k

end Orient.Vib.Pinned.Net
