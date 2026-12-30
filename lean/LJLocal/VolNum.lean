import LJLocal.VolSetup

/-!
# The numerical inequalities of Lemma 9.2
-/

open scoped Real

namespace LJ.Local

open LJ

/-- Bound for a point attached by one bond, `γ = u κ₁ / 2`. -/
noncomputable def VV1 (u : ℝ) : ℝ := π * aLJ ^ 2 * √(π / (u * kap1 / 2))

/-- Bound for a point attached by two bonds. -/
noncomputable def VV2 (u : ℝ) : ℝ := 2 * π * aLJ ^ 2 / (3.394 * (u * kap1 / 2))

lemma VV2_pos {u : ℝ} (hu : 0 < u) : 0 < VV2 u := by
  have := Real.pi_pos
  have := aLJ_pos
  unfold VV2 kap1; positivity

lemma aLJ_sq_le : aLJ ^ 2 ≤ 0.98049 := by
  have ha := aLJ_pos
  have h1 : (aLJ ^ 2) ^ 3 * A6 = 1 := by
    rw [A6, ← pow_mul]; exact mul_inv_cancel₀ (pow_ne_zero _ ha.ne')
  by_contra h
  have h2 := pow_lt_pow_left₀ (not_le.mp h) (by norm_num) (three_ne_zero)
  have h3 := A6_bounds.1
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (aLJ ^ 2) ^ 3 by positivity)
  rw [h1] at h4
  norm_num at h2 h4
  linarith

/-- `V₂ ≤ v / (2u)`, `v = 1.545`. -/
lemma VV2_le {u : ℝ} (hu : 0 < u) : VV2 u ≤ 1.545 / (2 * u) := by
  have h1 := Real.pi_lt_d6
  have h2 := aLJ_sq_le
  have h0 : 0 < aLJ ^ 2 := pow_pos aLJ_pos 2
  have h3 : π * aLJ ^ 2 ≤ 3.141593 * 0.98049 :=
    mul_le_mul h1.le h2 h0.le (by norm_num)
  unfold VV2 kap1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 4 * u by positivity)
  norm_num at h4 ⊢
  linarith

lemma cell_le {u : ℝ} (hu : 0 < u) : aLJ ^ 2 / 4 ≤ VV2 u * (0.318 * u) := by
  have h1 := Real.pi_gt_d6
  have h0 : 0 < aLJ ^ 2 := pow_pos aLJ_pos 2
  have e : VV2 u * (0.318 * u) = aLJ ^ 2 * (π * (2 * 0.318 / (3.394 * (47 / 10 / 2)))) := by
    unfold VV2 kap1
    field_simp
  rw [e, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ h0.le
  have := mul_le_mul_of_nonneg_right h1.le
    (show (0 : ℝ) ≤ 2 * 0.318 / (3.394 * (47 / 10 / 2)) by norm_num)
  refine le_trans ?_ this
  norm_num

lemma VV1_le {u : ℝ} (hu : 0 < u) : VV1 u ≤ VV2 u * (4.62 * √u) := by
  have h1 := Real.pi_lt_d6
  have hpi := Real.pi_pos
  have h0 : 0 < aLJ ^ 2 := pow_pos aLJ_pos 2
  have hs : 0 < √u := Real.sqrt_pos.mpr hu
  have hsq : √u ^ 2 = u := Real.sq_sqrt hu.le
  have e : VV2 u * (4.62 * √u) = π * aLJ ^ 2 * (2 * 4.62 / (3.394 * (47 / 10 / 2)) / √u) := by
    unfold VV2 kap1
    have : u = √u * √u := by rw [← pow_two, hsq]
    field_simp
    rw [hsq]
  rw [e, VV1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [div_pow, hsq, kap1, div_le_div_iff₀ (by positivity) hu]
  have := mul_le_mul_of_nonneg_right h1.le hu.le
  norm_num at this ⊢
  linarith

/-- The weight of a non-hexagonal particle beats the loss of volume. -/
lemma bad_le {u : ℝ} (hu : 2e10 ≤ u) :
    (0.318 * u) ^ 7 * (4.62 * √u) ^ 6 * Real.exp (-(u / (2 * K1c))) ≤ 1 := by
  have hu0 : 0 < u := by norm_num at hu; linarith
  have hsq : √u ^ 6 = u ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Real.sq_sqrt hu0.le]
  set y := u / 802e6 with hy
  have hy1 : 24.93 ≤ y := by
    rw [hy, le_div_iff₀ (by norm_num)]; norm_num at hu ⊢; linarith
  have huy : u = 802e6 * y := by rw [hy]; field_simp
  have e1 : u / (2 * K1c) = 10 * y := by rw [hy, K1c]; ring
  -- `1.13 u ≤ e^y`
  have h24 : (2.2e10 : ℝ) ≤ Real.exp 24 := by
    have h1 : Real.exp 24 = Real.exp 1 ^ 24 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h2 24)
    norm_num
  have hexp : 1.13 * u ≤ Real.exp y := by
    have h1 := Real.add_one_le_exp (y - 24)
    have h2 : Real.exp y = Real.exp 24 * Real.exp (y - 24) := by rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    have h3 : (2.2e10 : ℝ) * (y - 24 + 1) ≤ Real.exp 24 * Real.exp (y - 24) :=
      mul_le_mul h24 h1 (by linarith) (Real.exp_pos _).le
    refine le_trans ?_ h3
    rw [huy]
    norm_num at hy1 ⊢
    linarith
  have h5 := pow_le_pow_left₀ (by positivity) hexp 10
  have h6 : Real.exp y ^ 10 = Real.exp (10 * y) := by rw [← Real.exp_nat_mul]; norm_num
  rw [h6] at h5
  rw [e1, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  refine le_trans ?_ h5
  have e2 : (0.318 * u) ^ 7 * (4.62 * √u) ^ 6 = (0.318 ^ 7 * 4.62 ^ 6) * u ^ 10 := by
    rw [mul_pow, mul_pow, hsq]; ring
  rw [e2, mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma one_le_R0 {u : ℝ} (hu : 2e10 ≤ u) : 1 ≤ 0.318 * u := by
  norm_num at hu ⊢; linarith

lemma one_le_R1 {u : ℝ} (hu : 2e10 ≤ u) : 1 ≤ 4.62 * √u := by
  have : 1 ≤ √u := by
    rw [Real.one_le_sqrt]; norm_num at hu; linarith
  norm_num; linarith

/-- The factor of a component without exit. -/
lemma R0_mul_R1 {u : ℝ} (hu : 0 < u) : 0.318 * u * (4.62 * √u) ≤ 1.5 * u ^ (3 / 2 : ℝ) := by
  have e : u ^ (3 / 2 : ℝ) = u * √u := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hu, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [e]
  have : 0 ≤ u * √u := by positivity
  norm_num
  linarith

end LJ.Local
