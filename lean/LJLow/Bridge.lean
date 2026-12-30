import LJLow.StatementThermo
import LJLow.Harm
import LJLow.Dom

/-!
# The harmonic constant

`harmConst m n ℓ` of the statement file is `thL m n ℓ`: the mean value over a fundamental domain of the dual
lattice is the integral over the torus.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal

namespace LJ.Low

open LJ LowStatement

/-! ### The Hessian -/

lemma innerSL_single (v : Plane) (j : Fin 2) : innerSL ℝ v (EuclideanSpace.single j 1) = v j := by
  rw [innerSL_apply_apply, inner_two]
  fin_cases j <;> simp

lemma hasFDerivAt_pw (p : ℝ) {v : Plane} (hv : v ≠ 0) :
    HasFDerivAt (fun x : Plane => (‖x‖ ^ 2) ^ (-p)) ((-p * (‖v‖ ^ 2) ^ (-p - 1)) • ((2 : ℝ) • innerSL ℝ v)) v := by
  have h0 : ‖v‖ ^ 2 ≠ 0 := by positivity
  have h1 := (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have h2 := h1.rpow_const (p := -p) (Or.inl h0)
  convert h2 using 2
  ext x; simp

/-- The second derivatives of a power of the distance. -/
lemma hasFDerivAt_pw2 (p : ℝ) {v : Plane} (hv : v ≠ 0) (j : Fin 2) :
    HasFDerivAt (fun x : Plane => -2 * p * ((‖x‖ ^ 2) ^ (-(p + 1)) * x j))
      ((-2 * p) • ((‖v‖ ^ 2) ^ (-(p + 1)) • (EuclideanSpace.proj j : Plane →L[ℝ] ℝ) +
        (v j) • ((-(p + 1) * (‖v‖ ^ 2) ^ (-(p + 1) - 1)) • ((2 : ℝ) • innerSL ℝ v)))) v :=
  ((hasFDerivAt_pw (p + 1) hv).mul (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).hasFDerivAt).const_mul (-2 * p)

lemma pw2_apply (p : ℝ) {v : Plane} (hv : v ≠ 0) (i j : Fin 2) :
    ((-2 * p) • ((‖v‖ ^ 2) ^ (-(p + 1)) • (EuclideanSpace.proj j : Plane →L[ℝ] ℝ) +
        (v j) • ((-(p + 1) * (‖v‖ ^ 2) ^ (-(p + 1) - 1)) • ((2 : ℝ) • innerSL ℝ v)))) (EuclideanSpace.single i 1) =
      pH p v i j := by
  have h0 : 0 < ‖v‖ ^ 2 := by positivity
  have e1 : (‖v‖ ^ 2) ^ (-(p + 1)) = (‖v‖ ^ 2) ^ (-p) / ‖v‖ ^ 2 := by
    rw [show -(p + 1) = -p - 1 by ring, Real.rpow_sub_one h0.ne']
  have e2 : (‖v‖ ^ 2) ^ (-(p + 1) - 1) = (‖v‖ ^ 2) ^ (-p) / (‖v‖ ^ 2) ^ 2 := by
    rw [Real.rpow_sub_one h0.ne', e1, div_div, pow_two (‖v‖ ^ 2)]
  have e3 : (EuclideanSpace.proj j : Plane →L[ℝ] ℝ) (EuclideanSpace.single i 1) = if i = j then 1 else 0 := by
    simp [eq_comm]
  simp only [_root_.smul_apply, _root_.add_apply, innerSL_single, e3, smul_eq_mul]
  rw [e1, e2, pH]
  ring

lemma clm_comb (c n m : ℝ) (A B : Plane →L[ℝ] ℝ) (w : Plane) : (c • (n • A - m • B)) w = c * (n * A w - m * B w) := by
  simp

/-- The Hessian of the potential. -/
lemma hess_pot {m n : ℝ} {v : Plane} (hv : v ≠ 0) (i j : Fin 2) : hess (pot m n) v i j = HV m n v i j := by
  have h1 : ∀ x : Plane, x ≠ 0 → fderiv ℝ (pot m n) x (EuclideanSpace.single j 1) =
      (n * (-2 * (m / 2) * ((‖x‖ ^ 2) ^ (-(m / 2 + 1)) * x j)) -
        m * (-2 * (n / 2) * ((‖x‖ ^ 2) ^ (-(n / 2 + 1)) * x j))) * (m - n)⁻¹ := fun x hx => by
    have h2 := (((hasFDerivAt_pw (m / 2) hx).const_mul n).sub ((hasFDerivAt_pw (n / 2) hx).const_mul m)).mul_const (m - n)⁻¹
    have h3 : pot m n =ᶠ[𝓝 x] fun x => (n * (‖x‖ ^ 2) ^ (-(m / 2)) - m * (‖x‖ ^ 2) ^ (-(n / 2))) * (m - n)⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      rw [pot, V_pow hy, div_eq_mul_inv]
    rw [(h2.congr_of_eventuallyEq h3).fderiv]
    simp only [_root_.smul_apply, _root_.sub_apply, innerSL_single, smul_eq_mul]
    rw [show -(m / 2) - 1 = -(m / 2 + 1) by ring, show -(n / 2) - 1 = -(n / 2 + 1) by ring]
    ring
  have h4 : (fun x => fderiv ℝ (pot m n) x (EuclideanSpace.single j 1)) =ᶠ[𝓝 v] fun x =>
      (n * (-2 * (m / 2) * ((‖x‖ ^ 2) ^ (-(m / 2 + 1)) * x j)) -
        m * (-2 * (n / 2) * ((‖x‖ ^ 2) ^ (-(n / 2 + 1)) * x j))) * (m - n)⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hv] with y hy using h1 y hy
  have h5 := (((hasFDerivAt_pw2 (m / 2) hv j).const_mul n).sub ((hasFDerivAt_pw2 (n / 2) hv j).const_mul m)).mul_const (m - n)⁻¹
  unfold hess
  rw [(h5.congr_of_eventuallyEq h4).fderiv, clm_comb, pw2_apply _ hv, pw2_apply _ hv, HV]
  ring

/-! ### Coordinates in the dual space -/

/-- `q ↦ (q · t₁, q · t₂)` for the basis `t₁, t₂` of the lattice. -/
noncomputable def qk (ℓ : ℝ) (q : Plane) : ℝ × ℝ := (inner ℝ q (triPoint ℓ (1, 0)), inner ℝ q (triPoint ℓ (0, 1)))

lemma qk_eq (ℓ : ℝ) (q : Plane) : qk ℓ q = (ℓ * q 0, ℓ * (q 0 / 2 + √3 / 2 * q 1)) := by
  unfold qk triPoint
  rw [inner_two, inner_two]
  ext <;> simp <;> ring

lemma inner_triPoint (ℓ : ℝ) (q : Plane) (p : Site) : inner ℝ q (triPoint ℓ p) = dotS p (qk ℓ q) := by
  rw [qk_eq, inner_two, dotS, triPoint]
  simp
  ring

/-- The coordinates as a linear equivalence. -/
noncomputable def qkL (ℓ : ℝ) (hℓ : 0 < ℓ) : Plane ≃ₗ[ℝ] ℝ × ℝ where
  toFun := qk ℓ
  map_add' x y := by simp only [qk, inner_add_left, Prod.mk_add_mk]
  map_smul' c x := by simp [qk, inner_smul_left]
  invFun k := !₂[k.1 / ℓ, 2 / √3 * (k.2 / ℓ - k.1 / ℓ / 2)]
  left_inv q := by
    rw [qk_eq]
    have h3 : √3 ≠ 0 := by positivity
    ext i; fin_cases i <;> simp <;> field_simp
    ring
  right_inv k := by
    rw [qk_eq]
    have h3 : √3 ≠ 0 := by positivity
    ext <;> simp <;> field_simp
    ring

lemma μ₂_eq : μ₂ = (ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (2 * Real.pi)⁻¹) •
    (volume : Measure (ℝ × ℝ)).restrict (Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi)) := by
  unfold μ₂ μ₁
  rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict, smul_smul, Measure.volume_eq_prod]

/-- The image of the fundamental domain. -/
lemma map_dualCell {ℓ : ℝ} (hℓ : 0 < ℓ) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
    Measure.map (qk ℓ) (volume.restrict (dualCell ℓ)) = c • μ₂ ∧ Measurable (qk ℓ) := by
  have hcont : Continuous (qk ℓ) := (qkL ℓ hℓ).toLinearMap.continuous_of_finiteDimensional
  let e := (qkL ℓ hℓ).toContinuousLinearEquiv
  have he : ⇑e = qk ℓ := rfl
  have hH : (Measure.map (qk ℓ) (volume : Measure Plane)).IsAddHaarMeasure := by
    rw [← he]; exact e.isAddHaarMeasure_map volume
  obtain ⟨c, h0, h1, h2⟩ : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ Measure.map (qk ℓ) (volume : Measure Plane) = c • (volume : Measure (ℝ × ℝ)) := by
    refine ⟨Measure.addHaarScalarFactor (Measure.map (qk ℓ) (volume : Measure Plane)) (volume : Measure (ℝ × ℝ)), ?_,
      ENNReal.coe_ne_top, Measure.isAddLeftInvariant_eq_smul _ _⟩
    exact ENNReal.coe_ne_zero.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  have hπ : 0 < 2 * Real.pi := by positivity
  set d := ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (2 * Real.pi)⁻¹ with hd
  have hd0 : d ≠ 0 := mul_ne_zero (by simpa using hπ) (by simpa using hπ)
  have hd1 : d ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ⟨c * d⁻¹, mul_ne_zero h0 (ENNReal.inv_ne_zero.mpr hd1), ENNReal.mul_ne_top h1 (ENNReal.inv_ne_top.mpr hd0), ?_, hcont.measurable⟩
  have hB : MeasurableSet (Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi) : Set (ℝ × ℝ)) := measurableSet_Ioc.prod measurableSet_Ioc
  have e1 : dualCell ℓ = qk ℓ ⁻¹' (Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi)) := rfl
  rw [e1, ← Measure.restrict_map hcont.measurable hB, h2, Measure.restrict_smul, μ₂_eq, ← hd, smul_smul, mul_assoc,
    ENNReal.inv_mul_cancel hd0 hd1, mul_one]

section
variable {m n ℓ : ℝ} (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ)
include hn hm hℓ

lemma dynMat_eq (q : Plane) : dynMat m n ℓ q = symb (dynK m n ℓ) (qk ℓ q) := by
  ext i j
  unfold dynK
  rw [← (symb_lap (A := fun z => HV m n (triPoint ℓ z)) (SPair.summable_HV hn hm hℓ) (qk ℓ q) i j).tsum_eq]
  unfold dynMat
  refine tsum_congr fun p => ?_
  rw [Matrix.smul_apply, smul_eq_mul, inner_triPoint, hess_pot (triPoint_ne_zero hℓ p.2)]

theorem harmConst_eq : harmConst m n ℓ = -Real.log (2 * Real.pi) + 1 / 2 * ldD m n ℓ := by
  obtain ⟨c, h0, h1, h2, hq⟩ := map_dualCell hℓ
  unfold harmConst
  congr 2
  rw [average_eq]
  have h3 : (volume.restrict (dualCell ℓ)).real univ = c.toReal := by
    have h4 : volume.restrict (dualCell ℓ) univ = c := by
      have h5 := congrArg (fun μ : Measure (ℝ × ℝ) => μ univ) h2
      simp only [Measure.map_apply hq MeasurableSet.univ, preimage_univ, Measure.smul_apply, measure_univ,
        smul_eq_mul, mul_one] at h5
      exact h5
    rw [Measure.real, h4]
  have hc : c.toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨h0, h1⟩
  have h6 : Measurable fun k => Real.log (symb (dynK m n ℓ) k).det := by
    have hS := fun i j => (continuous_symb (SPair.summable_dynK hn hm hℓ) i j).measurable
    simp only [Matrix.det_fin_two]
    exact Real.measurable_log.comp (((hS 0 0).mul (hS 1 1)).sub ((hS 0 1).mul (hS 1 0)))
  have h7 : ∫ q in dualCell ℓ, Real.log (dynMat m n ℓ q).det = c.toReal * ldD m n ℓ := by
    simp_rw [dynMat_eq hn hm hℓ]
    rw [← integral_map hq.aemeasurable (f := fun k => Real.log (symb (dynK m n ℓ) k).det) h6.aestronglyMeasurable,
      h2, integral_smul_measure, smul_eq_mul]
    rfl
  rw [h3, h7, smul_eq_mul, inv_mul_cancel_left₀ hc]

/-! ### The dynamical matrix -/

omit hn hm hℓ in
lemma sym_pos_of_notMem {q : Plane} (hq : q ∉ dualLattice ℓ) : 0 < sym (qk ℓ q) := by
  have h1 := Real.cos_le_one (qk ℓ q).1
  have h2 := Real.cos_le_one (qk ℓ q).2
  by_contra hc
  unfold sym at hc
  push Not at hc
  have h3 : Real.cos (qk ℓ q).1 = 1 := by linarith
  have h4 : Real.cos (qk ℓ q).2 = 1 := by linarith
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp h3
  obtain ⟨l, hl⟩ := (Real.cos_eq_one_iff _).mp h4
  refine hq fun p => ⟨p.1 * k + p.2 * l, ?_⟩
  rw [inner_triPoint, dotS, ← hk, ← hl]
  push_cast; ring

/-- The lemma on the harmonic constant. -/
theorem harmonic_constant (hℓa : ℓ ≤ Gen.spacing m n) :
    (∀ q : Plane, q ∉ dualLattice ℓ → (dynMat m n ℓ q).PosDef) ∧
      IntegrableOn (fun q => Real.log (dynMat m n ℓ q).det) (dualCell ℓ) ∧
      0 < volume (dualCell ℓ) ∧ volume (dualCell ℓ) < ⊤ := by
  obtain ⟨S, -⟩ := exists_good hn hm hℓ hℓa
  obtain ⟨c, hc, h⟩ := S.dynK_lower hn hm hℓ
  obtain ⟨c', h0, h1, h2, hq⟩ := map_dualCell hℓ
  have hs := SPair.dynK_symm m n ℓ
  have hS := SPair.summable_dynK hn hm hℓ
  have h4 : volume.restrict (dualCell ℓ) univ = c' := by
    have h5 := congrArg (fun μ : Measure (ℝ × ℝ) => μ univ) h2
    simp only [Measure.map_apply hq MeasurableSet.univ, preimage_univ, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one] at h5
    exact h5
  rw [Measure.restrict_apply_univ] at h4
  refine ⟨fun q hqn => ?_, ?_, ?_, ?_⟩
  · rw [dynMat_eq hn hm hℓ]
    exact symb_posDef hs hc h (sym_pos_of_notMem hqn)
  · have h6 := (integrable_log_det hS hs hc h).smul_measure h1
    rw [← h2] at h6
    have h7 := h6.comp_measurable hq
    unfold IntegrableOn
    refine h7.congr (ae_of_all _ fun q => ?_)
    simp only [Function.comp_apply, dynMat_eq hn hm hℓ]
  · rw [h4]; exact pos_iff_ne_zero.mpr h0
  · rw [h4]; exact lt_top_iff_ne_top.mpr h1

end

end LJ.Low