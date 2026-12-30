import LJLow.Linalg
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Gaussian integrals

`gauss_integral`: `∫ exp(-½ x·Sx) dx = (√2π)^n / √det S` for positive definite `S`.
-/

namespace LJ.Low

open MeasureTheory Matrix
open scoped MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
lemma exp_neg_half_dot (y : n → ℝ) :
    Real.exp (-(1 / 2) * (y ⬝ᵥ y)) = ∏ i, Real.exp (-(1 / 2) * y i ^ 2) := by
  rw [← Real.exp_sum, dotProduct, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq n] in
lemma gauss_std_integrable :
    Integrable fun y : n → ℝ => Real.exp (-(1 / 2) * (y ⬝ᵥ y)) := by
  simp_rw [exp_neg_half_dot]
  exact Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)

omit [DecidableEq n] in
lemma gauss_std : ∫ y : n → ℝ, Real.exp (-(1 / 2) * (y ⬝ᵥ y)) =
    Real.sqrt (2 * Real.pi) ^ Fintype.card n := by
  simp_rw [exp_neg_half_dot]
  rw [integral_fintype_prod_volume_eq_prod (fun (_ : n) (t : ℝ) => Real.exp (-(1 / 2) * t ^ 2)),
    Finset.prod_const, integral_gaussian, Finset.card_univ]
  congr 2
  ring

/-- A square root. -/
lemma exists_root {S : Matrix n n ℝ} (hS : S.PosDef) :
    ∃ B : Matrix n n ℝ, B.det ≠ 0 ∧ |B.det| = Real.sqrt S.det ∧
      ∀ x : n → ℝ, x ⬝ᵥ S *ᵥ x = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix n n ℝ, S = Bᴴ * B :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.posSemidef.nonneg
  have hdet : S.det = B.det ^ 2 := by
    rw [hB, det_mul, conjTranspose_eq_transpose_of_trivial, det_transpose, sq]
  have h0 : B.det ≠ 0 := by
    intro h
    have := hS.det_pos
    rw [hdet, h] at this
    norm_num at this
  refine ⟨B, h0, by rw [hdet, Real.sqrt_sq_eq_abs], fun x => ?_⟩
  rw [hB, conjTranspose_eq_transpose_of_trivial, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]

/-- Change of variables `y = Bx`. -/
lemma integral_comp_mulVec {B : Matrix n n ℝ} (hB : B.det ≠ 0) (f : (n → ℝ) → ℝ) :
    ∫ x, f (B *ᵥ x) = |B.det|⁻¹ * ∫ y, f y := by
  have hinj : Function.Injective (toLin' B) := by
    have : IsUnit B := (isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hB)
    exact mulVec_injective_iff_isUnit.mpr this
  have hemb : MeasurableEmbedding (toLin' B) :=
    ((toLin' B).isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)).measurableEmbedding
  have h1 := hemb.integral_map (μ := (volume : Measure (n → ℝ))) f
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hB, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, abs_inv] at h1
  rw [h1]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [toLin'_apply])

lemma integrable_comp_mulVec {B : Matrix n n ℝ} (hB : B.det ≠ 0) {f : (n → ℝ) → ℝ}
    (hf : Integrable f) : Integrable fun x => f (B *ᵥ x) := by
  have hinj : Function.Injective (toLin' B) := by
    have : IsUnit B := (isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hB)
    exact mulVec_injective_iff_isUnit.mpr this
  have hemb : MeasurableEmbedding (toLin' B) :=
    ((toLin' B).isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)).measurableEmbedding
  have h1 := hemb.integrable_map_iff (μ := (volume : Measure (n → ℝ))) (g := f)
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hB] at h1
  have h2 := h1.mp (hf.smul_measure ENNReal.ofReal_ne_top)
  exact h2.congr (Filter.Eventually.of_forall fun x => by
    simp only [Function.comp, toLin'_apply])

theorem gauss_integrable {S : Matrix n n ℝ} (hS : S.PosDef) :
    Integrable fun x : n → ℝ => Real.exp (-(1 / 2) * (x ⬝ᵥ S *ᵥ x)) := by
  obtain ⟨B, h0, _, h2⟩ := exists_root hS
  simp_rw [h2]
  exact integrable_comp_mulVec h0 gauss_std_integrable

/-- The Gaussian integral. -/
theorem gauss_integral {S : Matrix n n ℝ} (hS : S.PosDef) :
    ∫ x : n → ℝ, Real.exp (-(1 / 2) * (x ⬝ᵥ S *ᵥ x)) =
      Real.sqrt (2 * Real.pi) ^ Fintype.card n / Real.sqrt S.det := by
  obtain ⟨B, h0, h1, h2⟩ := exists_root hS
  simp_rw [h2]
  rw [integral_comp_mulVec h0 fun y => Real.exp (-(1 / 2) * (y ⬝ᵥ y)), gauss_std, h1]
  ring

/-- The Gaussian integral with a factor. -/
theorem gauss_integral_smul {S : Matrix n n ℝ} (hS : S.PosDef) {c : ℝ} (hc : 0 < c) :
    ∫ x : n → ℝ, Real.exp (-(c / 2) * (x ⬝ᵥ S *ᵥ x)) =
      Real.sqrt (2 * Real.pi / c) ^ Fintype.card n / Real.sqrt S.det := by
  have h1 : (c • S).PosDef := hS.smul hc
  have h2 := gauss_integral h1
  have h3 : ∀ x : n → ℝ, -(1 / 2) * (x ⬝ᵥ (c • S) *ᵥ x) = -(c / 2) * (x ⬝ᵥ S *ᵥ x) := by
    intro x
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
  simp_rw [h3] at h2
  have h4 : Real.sqrt (c ^ Fintype.card n) = Real.sqrt c ^ Fintype.card n := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt hc.le]
  rw [h2, det_smul, Real.sqrt_mul (pow_nonneg hc.le _), h4,
    Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi), div_pow, div_div]

end LJ.Low
