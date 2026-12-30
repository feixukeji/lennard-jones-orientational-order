import LJLow.Expand

/-!
# Dilations: the second difference of a pair term

For `p² = 1 + ε`, `q² = 1 - ε` the expression `½ (p² V(M + W/p) + q² V(M + W/q)) - V(M + W)` vanishes if `V` is quadratic without
linear term.  In general it is `-λ ∇V(M) · W` up to `ε² |W|³`, with `λ = 1 - (p + q)/2`.
-/

open Set

namespace LJ.Low

open LJ

lemma LV_add (m n : ℝ) (v x y : Plane) : LV m n v (x + y) = LV m n v x + LV m n v y := by
  unfold LV pL; rw [inner_add_right]; ring

lemma LV_zero (m n : ℝ) (v : Plane) : LV m n v 0 = 0 := by unfold LV pL; simp

lemma bf_smul' (M : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) (ζ : Plane) : bf M (t • ζ) (t • ζ) = t ^ 2 * bf M ζ ζ := bf_smul M t ζ

/-- The numbers `p = √(1 + ε)`, `q = √(1 - ε)`. -/
structure PQ (ε p q : ℝ) : Prop where
  e0 : 0 < ε
  e1 : ε ≤ 1 / 2
  p0 : 0 < p
  q0 : 0 < q
  hp : p ^ 2 = 1 + ε
  hq : q ^ 2 = 1 - ε

lemma exists_PQ {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : PQ ε √(1 + ε) √(1 - ε) :=
  ⟨h0, h1, Real.sqrt_pos.mpr (by linarith), Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)⟩

section
variable {ε p q : ℝ} (h : PQ ε p q)
include h

lemma PQ.p_ge : 1 ≤ p := by nlinarith [h.hp, h.p0, h.e0]
lemma PQ.p_le : p ≤ 1 + ε := by nlinarith [h.hp, h.p0, h.e0, h.p_ge]
lemma PQ.q_le : q ≤ 1 := by nlinarith [h.hq, h.q0, h.e0]
lemma PQ.q_ge : 1 - ε ≤ q := by nlinarith [h.hq, h.q0, h.e0, h.q_le]
lemma PQ.pi_mem : |p⁻¹ - 1| ≤ ε := by
  have h1 := h.p_ge
  have h2 : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have h3 : 1 - ε ≤ p⁻¹ := by
    rw [le_inv_comm₀ (by linarith [h.e1]) h.p0, le_inv_comm₀ h.p0 (by linarith [h.e1])]
    rw [le_inv_comm₀ (by linarith [h.e1]) h.p0]
    refine h.p_le.trans ?_
    rw [← one_div, le_div_iff₀ (by linarith [h.e1])]
    nlinarith [h.e0]
  rw [abs_le]; constructor <;> linarith [h.e0]
lemma PQ.qi_mem : |q⁻¹ - 1| ≤ ε := by
  have h1 := h.q_le
  have h2 : 1 ≤ q⁻¹ := (one_le_inv₀ h.q0).mpr h1
  have h3 : q⁻¹ ≤ 1 + ε := by
    rw [inv_le_comm₀ h.q0 (by linarith [h.e0])]
    rw [← one_div, div_le_iff₀ (by linarith [h.e0])]
    have h4 : (1 + ε) ^ 2 * q ^ 2 ≥ 1 := by rw [h.hq]; nlinarith [h.e0, h.e1, mul_pos h.e0 h.e0]
    nlinarith [h.q0, h.e0, mul_pos h.q0 (show 0 < 1 + ε by linarith [h.e0])]
  rw [abs_le]; constructor <;> linarith [h.e0]

lemma PQ.lam_nonneg : 0 ≤ 1 - (p + q) / 2 := by nlinarith [h.hp, h.hq, sq_nonneg (p - q), h.p0, h.q0]
lemma PQ.lam_le : 1 - (p + q) / 2 ≤ ε ^ 2 := by
  have h1 : 4 * (1 - (p + q) / 2) = (1 - p) ^ 2 + (1 - q) ^ 2 := by nlinarith [h.hp, h.hq]
  have h2 : (1 - p) ^ 2 ≤ ε ^ 2 := by nlinarith [h.p_ge, h.p_le, h.e0]
  have h3 : (1 - q) ^ 2 ≤ ε ^ 2 := by nlinarith [h.q_ge, h.q_le, h.e0]
  nlinarith [sq_nonneg ε]

/-- The algebra of the second difference. -/
lemma PQ.second {f0 f1 f2 L H R : ℝ} (h1 : |f1 - f0 - (p⁻¹ - 1) * L - (p⁻¹ - 1) ^ 2 * H / 2| ≤ R)
    (h2 : |f2 - f0 - (q⁻¹ - 1) * L - (q⁻¹ - 1) ^ 2 * H / 2| ≤ R) :
    |(p ^ 2 * f1 + q ^ 2 * f2) / 2 - f0 + (1 - (p + q) / 2) * (L - H)| ≤ R := by
  have hp := h.p0.ne'
  have hq := h.q0.ne'
  have e1 : (p ^ 2 * f1 + q ^ 2 * f2) / 2 - f0 + (1 - (p + q) / 2) * (L - H) =
      p ^ 2 / 2 * (f1 - f0 - (p⁻¹ - 1) * L - (p⁻¹ - 1) ^ 2 * H / 2) + q ^ 2 / 2 * (f2 - f0 - (q⁻¹ - 1) * L - (q⁻¹ - 1) ^ 2 * H / 2) := by
    have k1 : p ^ 2 * (p⁻¹ - 1) = p - p ^ 2 := by field_simp
    have k2 : q ^ 2 * (q⁻¹ - 1) = q - q ^ 2 := by field_simp
    have k3 : p ^ 2 * (p⁻¹ - 1) ^ 2 = (1 - p) ^ 2 := by field_simp
    have k4 : q ^ 2 * (q⁻¹ - 1) ^ 2 = (1 - q) ^ 2 := by field_simp
    have k5 : p ^ 2 + q ^ 2 = 2 := by rw [h.hp, h.hq]; ring
    linear_combination (1 / 2 * L) * k1 + (1 / 2 * L) * k2 + (1 / 4 * H) * k3 + (1 / 4 * H) * k4 +
      (f0 / 2 - L / 2 + H / 4) * k5
  have h3 := h.hp
  have h4 := h.hq
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ p ^ 2 / 2 by positivity), abs_of_nonneg (show 0 ≤ q ^ 2 / 2 by positivity)]
  have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ p ^ 2 / 2 by positivity)
  have h6 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ q ^ 2 / 2 by positivity)
  have h7 : p ^ 2 / 2 * R + q ^ 2 / 2 * R = R := by rw [h3, h4]; ring
  linarith

end

section
variable {m n : ℝ} (hn : 2 < n) (hm : n < m)
include hn hm

/-- The linear part. -/
lemma LV_bound {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ζ : Plane, δ ≤ ‖v‖ → |LV m n v ζ| ≤ C * dcy n v * ‖ζ‖ := by
  obtain ⟨C, hC, h⟩ := V_taylor hn hm hδ
  obtain ⟨D, hD, hV⟩ := SPair.abs_V_le hn hm (show 0 < δ / 2 by positivity)
  obtain ⟨E, hE, hH⟩ := HV_bound hn hm hδ
  -- by homogeneity it is enough to treat vectors of length `δ / 4`
  have key : ∀ v ζ : Plane, δ ≤ ‖v‖ → ‖ζ‖ = δ / 4 → |LV m n v ζ| ≤ (C + D * ((1 + δ) ^ n + 1) + 2 * E) * (1 + δ) ^ 3 * dcy n v := by
    intro v ζ hv hζ
    have h1 := h v ζ hv hζ.le
    have h2 := hV v (by linarith)
    have h3 := hV (v + ζ) (by have := norm_sub_norm_le v (-ζ); rw [norm_neg, sub_neg_eq_add] at this; linarith)
    have h4 : dcy n (v + ζ) ≤ (1 + δ) ^ n * dcy n v := by
      have h5 := dcy_shift (show 0 ≤ n by linarith) ζ (-v)
      rw [sub_neg_eq_add, dcy_neg, add_comm] at h5
      exact h5.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) (dcy_pos n v).le)
    have h5 := bf_le (hH v hv) ζ
    have hd := dcy_pos n v
    have h6 : ‖ζ‖ ^ 3 ≤ (1 + δ) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 3
    have h7 : ‖ζ‖ ^ 2 ≤ (1 + δ) ^ 3 := by
      calc ‖ζ‖ ^ 2 ≤ (1 + δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
        _ ≤ (1 + δ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h8 : (1 : ℝ) ≤ (1 + δ) ^ 3 := one_le_pow₀ (by linarith)
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (1 + δ) ^ n := ⟨_, rfl⟩
    have hA0 : 0 < A := by rw [hA]; positivity
    rw [← hA] at h4 ⊢
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (1 + δ) ^ 3 := ⟨_, rfl⟩
    rw [← hB] at h6 h7 h8 ⊢
    have k1 : C * dcy n v * ‖ζ‖ ^ 3 ≤ C * dcy n v * B := mul_le_mul_of_nonneg_left h6 (by positivity)
    have k2 : 4 * (E * dcy n v) * ‖ζ‖ ^ 2 ≤ 4 * (E * dcy n v) * B := mul_le_mul_of_nonneg_left h7 (by positivity)
    have k3 : D * dcy n (v + ζ) ≤ D * (A * dcy n v) := mul_le_mul_of_nonneg_left h4 hD
    have k4 : D * (A * dcy n v) ≤ D * (A * dcy n v) * B := le_mul_of_one_le_right (by positivity) h8
    have k5 : D * dcy n v ≤ D * dcy n v * B := le_mul_of_one_le_right (by positivity) h8
    have e : LV m n v ζ = -(Gen.V m n ‖v + ζ‖ - Gen.V m n ‖v‖ - LV m n v ζ - bf (HV m n v) ζ ζ / 2) + Gen.V m n ‖v + ζ‖ -
        Gen.V m n ‖v‖ - bf (HV m n v) ζ ζ / 2 := by ring
    rw [abs_le] at h1 h2 h3 h5 ⊢
    have e2 : (C + D * (A + 1) + 2 * E) * B * dcy n v = C * dcy n v * B + D * (A * dcy n v) * B + D * dcy n v * B +
        4 * (E * dcy n v) * B / 2 := by ring
    rw [e2]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]
  refine ⟨(C + D * ((1 + δ) ^ n + 1) + 2 * E) * (1 + δ) ^ 3 * (4 / δ), by positivity, fun v ζ hv => ?_⟩
  rcases eq_or_ne ζ 0 with rfl | hζ
  · rw [LV_zero, abs_zero, norm_zero, mul_zero]
  · have hζ0 : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
    have h1 := key v ((δ / 4 / ‖ζ‖) • ζ) hv (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp)
    rw [LV_smul, abs_mul, abs_of_pos (show 0 < δ / 4 / ‖ζ‖ by positivity)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 / δ * ‖ζ‖ by positivity)
    have h3 : 4 / δ * ‖ζ‖ * (δ / 4 / ‖ζ‖ * |LV m n v ζ|) = |LV m n v ζ| := by field_simp
    rw [h3] at h2
    refine h2.trans (le_of_eq (by ring))

/-- The second difference of one pair term. -/
theorem V_dil {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ M W : Plane, δ ≤ ‖M‖ → ‖W‖ ≤ δ / 16 → ∀ ε p q : ℝ, PQ ε p q →
    |(p ^ 2 * Gen.V m n ‖M + p⁻¹ • W‖ + q ^ 2 * Gen.V m n ‖M + q⁻¹ • W‖) / 2 - Gen.V m n ‖M + W‖ + (1 - (p + q) / 2) * LV m n M W| ≤
      C * ε ^ 2 * dcy n M * ‖W‖ ^ 3 := by
  obtain ⟨C, hC, h⟩ := V_taylor hn hm (show 0 < δ / 2 by positivity)
  refine ⟨37 * C * ((1 + δ) ^ n + 1), by positivity, fun M W hM hW ε p q hpq => ?_⟩
  have hv : δ / 2 ≤ ‖M + W‖ := by have := norm_sub_norm_le M (-W); rw [norm_neg, sub_neg_eq_add] at this; linarith
  have hd := dcy_pos n M
  have h4 : dcy n (M + W) ≤ (1 + δ) ^ n * dcy n M := by
    have h5 := dcy_shift (show 0 ≤ n by linarith) W (-M)
    rw [sub_neg_eq_add, dcy_neg, add_comm] at h5
    exact h5.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) hd.le)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (1 + δ) ^ n + 1 := ⟨_, rfl⟩
  have hA0 : 1 ≤ A := by
    have : 0 < (1 + δ) ^ n := by positivity
    linarith
  have hd' : dcy n (M + W) ≤ A * dcy n M := by rw [hA, add_mul]; linarith
  have hd'' : dcy n M ≤ A * dcy n M := le_mul_of_one_le_left hd.le hA0
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = C * (A * dcy n M) * ‖W‖ ^ 3 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  -- expansions around `M + W`
  have ex : ∀ r : ℝ, |r| ≤ 1 → |Gen.V m n ‖M + W + r • W‖ - Gen.V m n ‖M + W‖ - r * LV m n (M + W) W -
      r ^ 2 * bf (HV m n (M + W)) W W / 2| ≤ |r| ^ 3 * B := fun r hr => by
    have h1 := h (M + W) (r • W) hv (by
      rw [norm_smul, Real.norm_eq_abs]
      have := mul_le_mul hr hW (norm_nonneg _) zero_le_one
      linarith)
    rw [LV_smul, bf_smul, norm_smul, Real.norm_eq_abs, mul_pow] at h1
    refine h1.trans ?_
    rw [hB]
    have := mul_le_mul_of_nonneg_left hd' (show 0 ≤ C * (|r| ^ 3 * ‖W‖ ^ 3) by positivity)
    calc _ = C * (|r| ^ 3 * ‖W‖ ^ 3) * dcy n (M + W) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  -- expansions around `M`
  have ey : ∀ r : ℝ, |r| ≤ 2 → |Gen.V m n ‖M + r • W‖ - Gen.V m n ‖M‖ - r * LV m n M W -
      r ^ 2 * bf (HV m n M) W W / 2| ≤ |r| ^ 3 * B := fun r hr => by
    have h1 := h M (r • W) (by linarith) (by
      rw [norm_smul, Real.norm_eq_abs]
      have := mul_le_mul hr hW (norm_nonneg _) (by norm_num)
      linarith)
    rw [LV_smul, bf_smul, norm_smul, Real.norm_eq_abs, mul_pow] at h1
    refine h1.trans ?_
    rw [hB]
    have := mul_le_mul_of_nonneg_left hd'' (show 0 ≤ C * (|r| ^ 3 * ‖W‖ ^ 3) by positivity)
    calc _ = C * (|r| ^ 3 * ‖W‖ ^ 3) * dcy n M := by ring
      _ ≤ _ := this
      _ = _ := by ring
  -- comparison of the two quadratic polynomials
  have cmp : |LV m n (M + W) W - bf (HV m n (M + W)) W W - LV m n M W| ≤ 8 * B := by
    have a1 := ex (-1) (by norm_num)
    have a2 := ex 1 (by norm_num)
    have b1 := ey 1 (by norm_num)
    have b2 := ey 2 (by norm_num)
    have e1 : M + W + (-1 : ℝ) • W = M := by rw [neg_one_smul]; abel
    have e2 : M + W + (1 : ℝ) • W = M + (2 : ℝ) • W := by rw [one_smul, two_smul, add_assoc]
    rw [e1] at a1
    rw [e2] at a2
    rw [one_smul] at b1
    norm_num at a1 a2 b1 b2
    rw [abs_le] at a1 a2 b1 b2 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2]
  have eP : ∀ r : ℝ, M + W + (r⁻¹ - 1) • W = M + r⁻¹ • W := fun r => by rw [sub_smul, one_smul]; abel
  have hp1 := hpq.pi_mem
  have hq1 := hpq.qi_mem
  have hε := hpq.e0
  have hε1 := hpq.e1
  have c1 := ex (p⁻¹ - 1) (by linarith)
  have c2 := ex (q⁻¹ - 1) (by linarith)
  rw [eP] at c1 c2
  have g1 : ∀ r : ℝ, |r| ≤ ε → |r| ^ 3 * B ≤ ε ^ 2 * B := fun r hr => by
    refine mul_le_mul_of_nonneg_right ?_ hB0
    calc |r| ^ 3 ≤ ε ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hr 3
      _ ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le (by linarith) (by norm_num)
  have s := hpq.second (c1.trans (g1 _ hp1)) (c2.trans (g1 _ hq1))
  have l0 := hpq.lam_nonneg
  have l1 := hpq.lam_le
  have s2 : |(1 - (p + q) / 2) * (LV m n (M + W) W - bf (HV m n (M + W)) W W - LV m n M W)| ≤ ε ^ 2 * (8 * B) := by
    rw [abs_mul, abs_of_nonneg l0]
    exact mul_le_mul l1 cmp (abs_nonneg _) (sq_nonneg _)
  have fin : (p ^ 2 * Gen.V m n ‖M + p⁻¹ • W‖ + q ^ 2 * Gen.V m n ‖M + q⁻¹ • W‖) / 2 - Gen.V m n ‖M + W‖ +
      (1 - (p + q) / 2) * LV m n M W = ((p ^ 2 * Gen.V m n ‖M + p⁻¹ • W‖ + q ^ 2 * Gen.V m n ‖M + q⁻¹ • W‖) / 2 -
      Gen.V m n ‖M + W‖ + (1 - (p + q) / 2) * (LV m n (M + W) W - bf (HV m n (M + W)) W W)) -
      (1 - (p + q) / 2) * (LV m n (M + W) W - bf (HV m n (M + W)) W W - LV m n M W) := by ring
  rw [fin]
  refine (abs_sub _ _).trans ((add_le_add s s2).trans ?_)
  have : 0 ≤ ε ^ 2 * B := by positivity
  rw [← hA]
  calc ε ^ 2 * B + ε ^ 2 * (8 * B) = 9 * (ε ^ 2 * B) := by ring
    _ ≤ 37 * (ε ^ 2 * B) := by linarith
    _ = _ := by rw [hB]; ring

end

end LJ.Low