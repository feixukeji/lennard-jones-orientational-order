import LJExp.Moment
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The error of the logarithmic cutoff

`∑_{r ∈ ℤ², |r| ≤ e^R + 2} (1 + |r|²)⁻¹ ≤ C (1 + R)`, and the resulting bound for the expectation of
`∑_{a ∈ X} b_R(a) (1 + ∑_{y ≠ a} (|a - y|^{-m} + |a - y|^{-n}))`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace LJ.Exp

open LJ LJ.Local

variable {m n β μ : ℝ}

lemma card_boxR (M : ℕ) : ((boxR M).card : ℝ) = (2 * M + 1) ^ 2 := by
  have h : (boxR M).card = (2 * M + 1) ^ 2 := by
    rw [boxR, Finset.card_product, Int.card_Icc,
      show ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 by omega, pow_two]
  rw [h]; push_cast; ring

lemma boxR_mono (M : ℕ) : boxR M ⊆ boxR (M + 1) := by
  intro r hr
  rw [boxR, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hr ⊢
  push_cast
  omega

lemma ia_shell {M : ℕ} {r : ℤ × ℤ} (h : r ∉ boxR M) :
    ia (intPt r) ≤ (1 + ((M : ℝ) + 1) ^ 2)⁻¹ := by
  unfold ia
  refine inv_anti₀ (by positivity) ?_
  rw [norm_intPt_sq]
  rw [boxR, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at h
  have key : ∀ a : ℤ, ¬ (-(M : ℤ) ≤ a ∧ a ≤ M) → ((M : ℝ) + 1) ^ 2 ≤ (a : ℝ) ^ 2 := by
    intro a ha
    have h1 : (M : ℤ) + 1 ≤ |a| := by
      rcases le_total 0 a with h0 | h0
      · rw [abs_of_nonneg h0]; omega
      · rw [abs_of_nonpos h0]; omega
    have h2 : (M : ℝ) + 1 ≤ |(a : ℝ)| := by exact_mod_cast h1
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    rwa [sq_abs] at h3
  have h4 : ¬ (-(M : ℤ) ≤ r.1 ∧ r.1 ≤ M) ∨ ¬ (-(M : ℤ) ≤ r.2 ∧ r.2 ≤ M) := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    exact h hc
  rcases h4 with h4 | h4
  · have := key _ h4; nlinarith [sq_nonneg (r.2 : ℝ)]
  · have := key _ h4; nlinarith [sq_nonneg (r.1 : ℝ)]

lemma sum_ia_le (M : ℕ) : ∑ r ∈ boxR M, ia (intPt r) ≤ 1 + 8 * (harmonic M : ℝ) := by
  induction M with
  | zero =>
    have h : boxR 0 = {0} := by
      ext r
      rw [boxR, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_singleton, Prod.ext_iff]
      push_cast
      simp only [Prod.fst_zero, Prod.snd_zero]
      omega
    rw [h, Finset.sum_singleton, harmonic_zero]
    simpa using ia_le_one (intPt 0)
  | succ M ih =>
    rw [← Finset.sum_sdiff (boxR_mono M), harmonic_succ]
    have h1 : ∑ r ∈ boxR (M + 1) \ boxR M, ia (intPt r) ≤
        ((boxR (M + 1) \ boxR M).card : ℝ) * (1 + ((M : ℝ) + 1) ^ 2)⁻¹ := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun r hr => ia_shell (Finset.mem_sdiff.mp hr).2
    have h2 : ((boxR (M + 1) \ boxR M).card : ℝ) = 8 * ((M : ℝ) + 1) := by
      rw [Finset.card_sdiff_of_subset (boxR_mono M), Nat.cast_sub (Finset.card_le_card (boxR_mono M)),
        card_boxR, card_boxR]
      push_cast; ring
    have h3 : 8 * ((M : ℝ) + 1) * (1 + ((M : ℝ) + 1) ^ 2)⁻¹ ≤ 8 * ((M : ℝ) + 1)⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [h2] at h1
    push_cast
    linarith

/-- The bound for `b_R` in the cell `r`. -/
noncomputable def bbs (R : ℝ) (r : ℤ × ℤ) : ℝ :=
  open Classical in if ‖intPt r‖ ≤ Real.exp R + 2 then 9 * ia (intPt r) else 0

lemma norm_le_of_lg {R : ℝ} {x : Plane} (h : lg x ≤ 2 * R) : ‖x‖ ≤ Real.exp R := by
  have h1 : 1 + ‖x‖ ^ 2 ≤ Real.exp (2 * R) := by
    rw [← Real.log_le_iff_le_exp (by positivity)]; exact h
  have h2 : Real.exp (2 * R) = Real.exp R ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2] at h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).mp (by linarith)

lemma bb_le_bbs {R : ℝ} {x : Plane} {r : ℤ × ℤ} (hx : x ∈ cell r) : bb R x ≤ bbs R r := by
  classical
  have hd := norm_cell hx
  have h1 : ‖intPt r‖ ≤ ‖x‖ + 2 := by
    have := norm_sub_le x (x - intPt r)
    rw [sub_sub_cancel] at this; linarith
  unfold bb bbs
  by_cases h : lg x ≤ 2 * R
  · rw [if_pos h, if_pos (h1.trans (by linarith [norm_le_of_lg h]))]
    unfold ia
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
  · rw [if_neg h]
    split_ifs
    · have := ia_pos (intPt r); positivity
    · exact le_rfl

lemma tsum_bbs {R : ℝ} (hR : 0 ≤ R) :
    ∑' r, ENNReal.ofReal (bbs R r) ≤ ENNReal.ofReal (225 * (1 + R)) := by
  classical
  set M : ℕ := ⌈Real.exp R + 2⌉₊ with hM
  have hMge : Real.exp R + 2 ≤ M := Nat.le_ceil _
  have hbn : ∀ r, 0 ≤ bbs R r := by
    intro r; unfold bbs; split_ifs
    · have := ia_pos (intPt r); positivity
    · exact le_rfl
  have hout : ∀ r ∉ boxR M, ENNReal.ofReal (bbs R r) = 0 := by
    intro r hr
    have h : ¬ ‖intPt r‖ ≤ Real.exp R + 2 := by
      intro h
      refine hr ?_
      have h0 : |(r.1 : ℝ)| ≤ M := (by simpa [intPt] using abs_coord_le (intPt r) 0 :
        |(r.1 : ℝ)| ≤ ‖intPt r‖).trans (h.trans hMge)
      have h1 : |(r.2 : ℝ)| ≤ M := (by simpa [intPt] using abs_coord_le (intPt r) 1 :
        |(r.2 : ℝ)| ≤ ‖intPt r‖).trans (h.trans hMge)
      rw [abs_le] at h0 h1
      rw [boxR, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2⟩,
        ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩⟩
    rw [bbs, if_neg h, ENNReal.ofReal_zero]
  rw [tsum_eq_sum (s := boxR M) hout, ← ENNReal.ofReal_sum_of_nonneg fun r _ => hbn r]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ∑ r ∈ boxR M, bbs R r ≤ 9 * ∑ r ∈ boxR M, ia (intPt r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    unfold bbs; split_ifs
    · exact le_rfl
    · have := ia_pos (intPt r); positivity
  have h2 := sum_ia_le M
  have h3 := harmonic_le_one_add_log M
  have h4 : Real.log M ≤ R + 2 := by
    have he : 1 ≤ Real.exp R := Real.one_le_exp hR
    have hM0 : (0 : ℝ) < M := by linarith
    rw [Real.log_le_iff_le_exp hM0]
    have h5 : (M : ℝ) < Real.exp R + 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h6 : (4 : ℝ) ≤ Real.exp 2 := by
      have h7 := Real.add_one_le_exp (1 : ℝ)
      have h8 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h8]; nlinarith
    rw [Real.exp_add]
    nlinarith
  linarith

/-- `C ∑_{a ∈ S} b_R(a) (1 + ∑_{y ≠ a} (|a - y|^{-m} + |a - y|^{-n}))`. -/
noncomputable def Dd (m n R C : ℝ) (S : Config) : ℝ≥0∞ :=
  ENNReal.ofReal C * ∫⁻ a, ENNReal.ofReal (bb R a) * (1 + Ph m n S a) ∂S.meas

lemma measurable_Dd (m n R C : ℝ) : Measurable (Dd m n R C) := by
  refine Measurable.const_mul ?_ _
  exact Config.measurable_lintegral (α := Config) (c := id) measurable_id
    (f := fun S a => ENNReal.ofReal (bb R a) * (1 + Ph m n S a))
    (((measurable_bb R).comp measurable_snd).ennreal_ofReal.mul
      (measurable_const.add (measurable_Ph m n)))

/-- The expectation of the error. -/
theorem Dd_mean (hn : 2 < n) (hm : n < m) (hβ : 0 < β) (μ : ℝ) : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ P : Measure Config, IsGibbs m n β μ P → ∀ R C : ℝ, 0 ≤ R → 0 ≤ C →
      ∫⁻ S, Dd m n R C S ∂P ≤ ENNReal.ofReal (C₀ * C * (1 + R)) := by
  obtain ⟨B, hB, h⟩ := local_moment hn hm hβ μ
  refine ⟨225 * B, by positivity, fun P hP R C hR hC => ?_⟩
  have hpt : ∀ S : Config, ∫⁻ a, ENNReal.ofReal (bb R a) * (1 + Ph m n S a) ∂S.meas ≤
      ∑' r, ENNReal.ofReal (bbs R r) * ∫⁻ a in cell r, (1 + Ph m n S a) ∂S.meas := by
    intro S
    calc ∫⁻ a, ENNReal.ofReal (bb R a) * (1 + Ph m n S a) ∂S.meas
        = ∫⁻ a in ⋃ r, cell r, ENNReal.ofReal (bb R a) * (1 + Ph m n S a) ∂S.meas := by
          rw [iUnion_cell, Measure.restrict_univ]
      _ ≤ ∑' r, ∫⁻ a in cell r, ENNReal.ofReal (bb R a) * (1 + Ph m n S a) ∂S.meas :=
          lintegral_iUnion_le _ _
      _ ≤ _ := by
          refine ENNReal.tsum_le_tsum fun r => ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact setLIntegral_mono' (measurableSet_cell r) fun a ha =>
            mul_le_mul_left (ENNReal.ofReal_le_ofReal (bb_le_bbs ha)) _
  have hPm : Measurable fun q : Config × Plane => 1 + Ph m n q.1 q.2 := (measurable_Ph m n).const_add 1
  have hmr : ∀ r, Measurable fun S : Config => ∫⁻ a in cell r, (1 + Ph m n S a) ∂S.meas := fun r =>
    Config.measurable_setLIntegral (α := Config) (c := id) measurable_id
      (f := fun S a => 1 + Ph m n S a) hPm (measurableSet_cell r)
  unfold Dd
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc _ ≤ ENNReal.ofReal C * ∫⁻ S, ∑' r, ENNReal.ofReal (bbs R r) *
          ∫⁻ a in cell r, (1 + Ph m n S a) ∂S.meas ∂P := mul_le_mul_right (lintegral_mono hpt) _
    _ = ENNReal.ofReal C * ∑' r, ENNReal.ofReal (bbs R r) *
          ∫⁻ S, ∫⁻ a in cell r, (1 + Ph m n S a) ∂S.meas ∂P := by
        rw [lintegral_tsum fun r => ((hmr r).const_mul _).aemeasurable]
        congr 1
        exact tsum_congr fun r => lintegral_const_mul _ (hmr r)
    _ ≤ ENNReal.ofReal C * ∑' r, ENNReal.ofReal (bbs R r) * ENNReal.ofReal B :=
        mul_le_mul_right (ENNReal.tsum_le_tsum fun r => mul_le_mul_right (h P hP r) _) _
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (225 * (1 + R)) * ENNReal.ofReal B) := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul_right (mul_le_mul_left (tsum_bbs hR) _) _
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC]
        congr 1; ring

end LJ.Exp
