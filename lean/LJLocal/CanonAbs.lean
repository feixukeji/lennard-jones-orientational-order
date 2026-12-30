import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lemma 9.4: expectations from ratios of partition functions

`ν` is a measure, `δ ≥ 0` almost everywhere, `Z t = ∫ e^{-tδ}`, and `P` is the probability measure
with density `e^{-βδ} / Z β`.
-/

open MeasureTheory
open scoped ENNReal

namespace LJ.Local

variable {X : Type*} [MeasurableSpace X]

/-- `Z(t) = ∫ e^{-tδ}`. -/
noncomputable def partZ (ν : Measure X) (δ : X → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (-t * δ x)) ∂ν

/-- The probability measure with density `e^{-βE}/Z`. -/
noncomputable def boltz (ν : Measure X) (E : X → ℝ) (β : ℝ) : Measure X :=
  (partZ ν E β)⁻¹ • ν.withDensity fun x => ENNReal.ofReal (Real.exp (-β * E x))

section

variable {ν : Measure X} {δ : X → ℝ} {β : ℝ}

lemma measurable_weight (hδ : Measurable δ) (t : ℝ) :
    Measurable fun x => ENNReal.ofReal (Real.exp (-t * δ x)) :=
  (Real.measurable_exp.comp (hδ.const_mul (-t))).ennreal_ofReal

/-- A constant shift of the energy does not change the measure. -/
lemma boltz_shift (hδ : Measurable δ) (c β : ℝ) :
    boltz ν (fun x => δ x + c) β = boltz ν δ β := by
  have h : ∀ x, ENNReal.ofReal (Real.exp (-β * (δ x + c))) =
      ENNReal.ofReal (Real.exp (-β * c)) * ENNReal.ofReal (Real.exp (-β * δ x)) := by
    intro x
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have h0 : ENNReal.ofReal (Real.exp (-β * c)) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have ht : ENNReal.ofReal (Real.exp (-β * c)) ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold boltz partZ
  simp only [h]
  rw [lintegral_const_mul _ (measurable_weight hδ β)]
  have e : (fun x => ENNReal.ofReal (Real.exp (-β * c)) * ENNReal.ofReal (Real.exp (-β * δ x))) =
      ENNReal.ofReal (Real.exp (-β * c)) • fun x => ENNReal.ofReal (Real.exp (-β * δ x)) := rfl
  rw [e, withDensity_smul _ (measurable_weight hδ β), smul_smul,
    ENNReal.mul_inv (Or.inl h0) (Or.inl ht), mul_right_comm, ENNReal.inv_mul_cancel h0 ht, one_mul]

lemma lintegral_boltz (hδ : Measurable δ) {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(boltz ν δ β) =
      (partZ ν δ β)⁻¹ * ∫⁻ x, ENNReal.ofReal (Real.exp (-β * δ x)) * g x ∂ν := by
  unfold boltz
  rw [lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_weight hδ β) hg]
  rfl

lemma boltz_apply_univ (hδ : Measurable δ) :
    boltz ν δ β Set.univ = (partZ ν δ β)⁻¹ * partZ ν δ β := by
  have := lintegral_boltz (ν := ν) (β := β) hδ (g := fun _ => 1) measurable_const
  simp only [lintegral_one, mul_one] at this
  exact this

lemma boltz_prob (hδ : Measurable δ) (h0 : partZ ν δ β ≠ 0) (ht : partZ ν δ β ≠ ⊤) :
    IsProbabilityMeasure (boltz ν δ β) :=
  ⟨by rw [boltz_apply_univ hδ, ENNReal.inv_mul_cancel h0 ht]⟩

lemma boltz_ac : boltz ν δ β ≪ ν :=
  (Measure.smul_absolutelyContinuous).trans (withDensity_absolutelyContinuous _ _)

lemma partZ_anti (h : ∀ᵐ x ∂ν, 0 ≤ δ x) {s t : ℝ} (hst : s ≤ t) : partZ ν δ t ≤ partZ ν δ s := by
  refine lintegral_mono_ae ?_
  filter_upwards [h] with x hx
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have := mul_le_mul_of_nonneg_right hst hx
  linarith

/-- `E e^{βδ/2} = Z(β/2) / Z(β)`. -/
lemma lintegral_exp_half (hδ : Measurable δ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (β / 2 * δ x)) ∂(boltz ν δ β) =
      partZ ν δ (β / 2) / partZ ν δ β := by
  have hm : Measurable fun x => ENNReal.ofReal (Real.exp (β / 2 * δ x)) :=
    (Real.measurable_exp.comp (hδ.const_mul (β / 2))).ennreal_ofReal
  rw [lintegral_boltz hδ hm, ENNReal.div_eq_inv_mul]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2; ring

/-- If `Z(β/2) ≤ e^L Z(β)` with `L ≥ 1`, then `E δ ≤ 2L/β`. -/
theorem expect_le (hδ : Measurable δ) (h : ∀ᵐ x ∂ν, 0 ≤ δ x) (hβ : 0 < β)
    (h0 : partZ ν δ β ≠ 0) (ht : partZ ν δ β ≠ ⊤) {L : ℝ} (hL : 1 ≤ L)
    (hr : partZ ν δ (β / 2) ≤ ENNReal.ofReal (Real.exp L) * partZ ν δ β) :
    ∫⁻ x, ENNReal.ofReal (δ x) ∂(boltz ν δ β) ≤ ENNReal.ofReal (2 * L / β) := by
  have hp := boltz_prob hδ h0 ht
  have h1 : ∀ᵐ x ∂(boltz ν δ β), ENNReal.ofReal (δ x) ≤
      ENNReal.ofReal (2 / β * Real.exp (-L)) * ENNReal.ofReal (Real.exp (β / 2 * δ x)) +
        ENNReal.ofReal (2 / β * (L - 1)) := by
    filter_upwards [boltz_ac.ae_le h] with x hx
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (mul_nonneg (by positivity) (by linarith))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : β / 2 * δ x ≤ Real.exp (β / 2 * δ x - L) + (L - 1) := by
      linarith [Real.add_one_le_exp (β / 2 * δ x - L)]
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 / β by positivity)
    have e1 : 2 / β * (β / 2 * δ x) = δ x := by field_simp
    have e2 : Real.exp (β / 2 * δ x - L) = Real.exp (-L) * Real.exp (β / 2 * δ x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1, e2] at h4
    linarith
  refine (lintegral_mono_ae h1).trans ?_
  have hm : Measurable fun x => ENNReal.ofReal (Real.exp (β / 2 * δ x)) :=
    (Real.measurable_exp.comp (hδ.const_mul (β / 2))).ennreal_ofReal
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hm, lintegral_exp_half hδ,
    lintegral_const, measure_univ, mul_one]
  have h5 : partZ ν δ (β / 2) / partZ ν δ β ≤ ENNReal.ofReal (Real.exp L) :=
    ENNReal.div_le_of_le_mul hr
  refine (add_le_add_left (mul_le_mul_right h5 _) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
    (mul_nonneg (by positivity) (by linarith))]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  ring

/-- `P(δ ≥ s) ≤ e^{L - βs/2}`. -/
theorem tail_le (hδ : Measurable δ) (hβ : 0 < β) (h0 : partZ ν δ β ≠ 0) {L : ℝ}
    (hr : partZ ν δ (β / 2) ≤ ENNReal.ofReal (Real.exp L) * partZ ν δ β) (s : ℝ) :
    boltz ν δ β {x | s ≤ δ x} ≤ ENNReal.ofReal (Real.exp (L - β * s / 2)) := by
  have hm : Measurable fun x => ENNReal.ofReal (Real.exp (β / 2 * δ x)) :=
    (Real.measurable_exp.comp (hδ.const_mul (β / 2))).ennreal_ofReal
  have h1 := mul_meas_ge_le_lintegral (μ := boltz ν δ β) hm
    (ENNReal.ofReal (Real.exp (β / 2 * s)))
  rw [lintegral_exp_half hδ] at h1
  have h2 := h1.trans (ENNReal.div_le_of_le_mul hr)
  have h3 : {x | s ≤ δ x} ⊆ {x | ENNReal.ofReal (Real.exp (β / 2 * s)) ≤
      ENNReal.ofReal (Real.exp (β / 2 * δ x))} := fun x hx =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hx (by positivity)))
  have h4 := (mul_le_mul_right (measure_mono (μ := boltz ν δ β) h3) _).trans h2
  have h5 := mul_le_mul_right h4 (ENNReal.ofReal (Real.exp (-(β / 2 * s))))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add] at h5
  refine h5.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_of_eq (by ring))))

/-- If `e^G Z(Mβ) ≤ Z(β)`, then `E δ ≥ G / ((M-1) β)`. -/
theorem expect_ge (hδ : Measurable δ) (h : ∀ᵐ x ∂ν, 0 ≤ δ x) (hβ : 0 < β)
    (h0 : partZ ν δ β ≠ 0) (ht : partZ ν δ β ≠ ⊤) {M G : ℝ} (hM : 1 < M)
    (hr : ENNReal.ofReal (Real.exp G) * partZ ν δ (M * β) ≤ partZ ν δ β) :
    ENNReal.ofReal (G / ((M - 1) * β)) ≤ ∫⁻ x, ENNReal.ofReal (δ x) ∂(boltz ν δ β) := by
  have hp := boltz_prob hδ h0 ht
  rcases le_or_gt G 0 with hG | hG
  · rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hG
      (mul_nonneg (by linarith) hβ.le))]
    exact zero_le
  have hc : 0 < (M - 1) * β := mul_pos (by linarith) hβ
  set c := (M - 1) * β with hcd
  -- `e^{-cδ} + e^{-G} c δ ≥ e^{-G} (1 + G)`
  have h1 : ∀ᵐ x ∂(boltz ν δ β), ENNReal.ofReal (Real.exp (-G) * (1 + G)) ≤
      ENNReal.ofReal (Real.exp (-c * δ x)) +
        ENNReal.ofReal (Real.exp (-G) * c) * ENNReal.ofReal (δ x) := by
    filter_upwards [boltz_ac.ae_le h] with x hx
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (Real.exp_pos _).le
      (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := Real.add_one_le_exp (G - c * δ x)
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-G)).le
    rw [← Real.exp_add, show -G + (G - c * δ x) = -c * δ x by ring] at h4
    linarith
  have hm : Measurable fun x => ENNReal.ofReal (Real.exp (-c * δ x)) := measurable_weight hδ c
  have h2 := lintegral_mono_ae h1
  rw [lintegral_const, measure_univ, mul_one, lintegral_add_left hm,
    lintegral_const_mul _ hδ.ennreal_ofReal] at h2
  have h3 : ∫⁻ x, ENNReal.ofReal (Real.exp (-c * δ x)) ∂(boltz ν δ β) ≤
      ENNReal.ofReal (Real.exp (-G)) := by
    rw [lintegral_boltz hδ hm]
    have e : ∫⁻ x, ENNReal.ofReal (Real.exp (-β * δ x)) * ENNReal.ofReal (Real.exp (-c * δ x)) ∂ν =
        partZ ν δ (M * β) := by
      refine lintegral_congr fun x => ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; rw [hcd]; ring
    rw [e]
    have h4 := mul_le_mul_right hr (ENNReal.ofReal (Real.exp (-G)))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, ENNReal.ofReal_one, one_mul] at h4
    refine (mul_le_mul_right h4 _).trans (le_of_eq ?_)
    rw [mul_comm (ENNReal.ofReal _), ← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul]
  have h4 := h2.trans (add_le_add_left h3 _)
  have e1 : ENNReal.ofReal (Real.exp (-G) * (1 + G)) =
      ENNReal.ofReal (Real.exp (-G)) + ENNReal.ofReal (Real.exp (-G) * G) := by
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
    congr 1; ring
  rw [e1] at h4
  have h5 := (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp h4
  have h6 := mul_le_mul_right h5 (ENNReal.ofReal (Real.exp G / c))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at h6
  have e2 : Real.exp G * Real.exp (-G) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have e3 : Real.exp G / c * (Real.exp (-G) * G) = G / c := by
    rw [show Real.exp G / c * (Real.exp (-G) * G) = (Real.exp G * Real.exp (-G)) * G / c by ring,
      e2, one_mul]
  have e4 : Real.exp G / c * (Real.exp (-G) * c) = 1 := by
    rw [show Real.exp G / c * (Real.exp (-G) * c) = (Real.exp G * Real.exp (-G)) * (c / c) by ring,
      e2, div_self hc.ne', one_mul]
  rwa [e3, e4, ENNReal.ofReal_one, one_mul] at h6

end

end LJ.Local
