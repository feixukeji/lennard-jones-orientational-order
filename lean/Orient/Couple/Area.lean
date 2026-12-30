import Orient.External
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Density comparison under a Lipschitz map. The endpoint maps need not
be injective: the one-sided area inequality is sufficient there. -/
open MeasureTheory Set Filter Module
open scoped ENNReal NNReal
noncomputable section
namespace Orient.Couple
variable {d : ℕ} {R : Measure (Vec d)} {f : Vec d → Vec d} {c : ℝ≥0}

lemma ac_of_lipschitz_map (hf : LipschitzWith c f) (h : R.map f ≪ volume) : R ≪ volume := by
  intro s hs
  let H : Measure (Vec d) := Measure.hausdorffMeasure (finrank ℝ (Vec d))
  have h₀ : H s = 0 := Measure.absolutelyContinuous_isAddHaarMeasure H volume hs
  have h₁ : H (f '' s) = 0 := nonpos_iff_eq_zero.mp <|
    (hf.hausdorffMeasure_image_le (by positivity : (0:ℝ) ≤ finrank ℝ (Vec d)) s).trans
      (by change _ * H s ≤ 0; rw [h₀, mul_zero])
  exact measure_mono_null (subset_preimage_image f s)
    (nonpos_iff_eq_zero.mp ((Measure.le_map_apply hf.continuous.aemeasurable _).trans
      (h (Measure.absolutelyContinuous_isAddHaarMeasure volume H h₁)).le))

lemma ac_map_of_antilipschitz (hf : AntilipschitzWith c f)
    (hm : Continuous f) (h : R ≪ volume) : R.map f ≪ volume := by
  intro s hs
  let H : Measure (Vec d) := Measure.hausdorffMeasure (finrank ℝ (Vec d))
  have h₀ : H s = 0 := Measure.absolutelyContinuous_isAddHaarMeasure H volume hs
  have h₁ : H (f ⁻¹' s) = 0 := nonpos_iff_eq_zero.mp <|
    (hf.hausdorffMeasure_preimage_le (by positivity : (0:ℝ) ≤ finrank ℝ (Vec d)) s).trans
      (by change _ * H s ≤ 0; rw [h₀, mul_zero])
  rw [(hm.measurableEmbedding hf.injective).map_apply]
  exact h (Measure.absolutelyContinuous_isAddHaarMeasure volume H h₁)

structure Density (R : Measure (Vec d)) (p : Vec d → ℝ) : Prop where
  meas : Measurable p
  nn : ∀ x, 0 ≤ p x
  eq : R = volume.withDensity (fun x => ENNReal.ofReal (p x))

lemma density_exists [IsFiniteMeasure R] (h : R ≪ volume) : ∃ p, Density R p := by
  refine ⟨fun x => (R.rnDeriv volume x).toReal, (R.measurable_rnDeriv _).ennreal_toReal,
    fun _ => ENNReal.toReal_nonneg, ?_⟩
  apply (R.withDensity_rnDeriv_eq volume h).symm.trans
  exact withDensity_congr_ae ((R.rnDeriv_lt_top volume).mono fun _ hx =>
    (ENNReal.ofReal_toReal hx.ne).symm)

lemma Density.ac {p : Vec d → ℝ} (hp : Density R p) : R ≪ volume := by
  rw [hp.eq]
  exact withDensity_absolutelyContinuous _ _

lemma Density.pos {p : Vec d → ℝ} (hp : Density R p) : ∀ᵐ x ∂R, 0 < p x := by
  rw [hp.eq, ae_withDensity_iff hp.meas.ennreal_ofReal]
  exact Eventually.of_forall fun x hx => ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hx)

def jac (f : Vec d → Vec d) (x : Vec d) := |(fderiv ℝ f x).det|

lemma measurable_jac (f : Vec d → Vec d) : Measurable (jac f) :=
  continuous_abs.measurable.comp
    (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ f))

private def imageVol (f : Vec d → Vec d) (S : Set (Vec d)) :=
  ((volume.restrict S).withDensity (fun x => ENNReal.ofReal (jac f x))).map f

private lemma area_le {S : Set (Vec d)} (hf : Continuous f) (hs : MeasurableSet S)
    (hd : ∀ x ∈ S, DifferentiableAt ℝ f x) :
    volume.restrict (f '' S) ≤ imageVol f S := by
  apply Measure.le_iff.mpr
  intro T ht
  rw [Measure.restrict_apply ht, imageVol, Measure.map_apply hf.measurable ht,
    withDensity_apply _ (hf.measurable ht), Measure.restrict_restrict (hf.measurable ht),
    ← image_preimage_inter]
  exact addHaar_image_le_lintegral_abs_det_fderiv volume ((hf.measurable ht).inter hs)
    (fun x hx => (hd x hx.2).hasFDerivAt.hasFDerivWithinAt)

private lemma area_integral {p : Vec d → ℝ} (hf : Continuous f)
    (hp : Density (R.map f) p) (S : Set (Vec d)) :
    (∫⁻ y, ENNReal.ofReal (p y) ∂imageVol f S) =
      ∫⁻ x in S, ENNReal.ofReal (jac f x * p (f x)) := by
  rw [imageVol, lintegral_map hp.meas.ennreal_ofReal hf.measurable,
    lintegral_withDensity_eq_lintegral_mul _ (g := fun x => ENNReal.ofReal (p (f x)))
      (measurable_jac f).ennreal_ofReal
      (hp.meas.ennreal_ofReal.comp hf.measurable)]
  have hn (x) : 0 ≤ jac f x := abs_nonneg _
  simp only [Pi.mul_apply, ENNReal.ofReal_mul (hn _)]

private lemma area_domain (hf : LipschitzWith c f) (hr : R ≪ volume) {s : Set (Vec d)}
    (hs : MeasurableSet s) :
    ∃ S ⊆ s, MeasurableSet S ∧ (∀ x ∈ S, DifferentiableAt ℝ f x) ∧
      R S = R s ∧ volume.restrict S = volume.restrict s := by
  let A := {x | DifferentiableAt ℝ f x}
  have hA : ∀ᵐ x ∂volume, x ∈ A := hf.ae_differentiableAt
  have he : s ∩ A =ᵐ[volume] s := by filter_upwards [hA] with x hx; simp [hx]
  exact ⟨s ∩ A, inter_subset_left, hs.inter (measurableSet_of_differentiableAt ℝ f),
    fun x hx => hx.2, measure_congr (he.filter_mono hr.ae_le), Measure.restrict_congr_set he⟩

lemma density_le {p r : Vec d → ℝ} (hf : LipschitzWith c f)
    (hr : Density R r) (hp : Density (R.map f) p) :
    ∀ᵐ x ∂R, r x ≤ jac f x * p (f x) := by
  have h : (fun x => ENNReal.ofReal (r x)) ≤ᵐ[volume]
      fun x => ENNReal.ofReal (jac f x * p (f x)) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hr.meas.ennreal_ofReal
    intro s hs _
    obtain ⟨S,_,hS,hd,he,hv⟩ := area_domain hf hr.ac hs
    rw [← withDensity_apply _ hs, ← hr.eq, ← he, ← hv, ← area_integral hf.continuous hp]
    apply (Measure.le_map_apply_image hf.continuous.aemeasurable S).trans
    rw [hp.eq, withDensity_apply']
    exact lintegral_mono' (area_le hf.continuous hS hd) le_rfl
  filter_upwards [h.filter_mono hr.ac.ae_le] with x hx
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (abs_nonneg _) (hp.nn (f x)))).mp hx

lemma density_ge {p r : Vec d → ℝ} (hf : LipschitzWith c f)
    (hinj : Function.Injective f) (hr : Density R r) (hp : Density (R.map f) p) :
    ∀ᵐ x ∂R, jac f x * p (f x) ≤ r x := by
  have h : (fun x => ENNReal.ofReal (jac f x * p (f x))) ≤ᵐ[volume]
      fun x => ENNReal.ofReal (r x) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (f := fun x => ENNReal.ofReal (jac f x * p (f x)))
      ((measurable_jac f).mul (hp.meas.comp hf.continuous.measurable)).ennreal_ofReal
    intro s hs _
    obtain ⟨S,_,hS,hd,he,hv⟩ := area_domain hf hr.ac hs
    have ha : imageVol f S = volume.restrict (f '' S) :=
      map_withDensity_abs_det_fderiv_eq_addHaar volume hS.nullMeasurableSet
        (fun x hx => (hd x hx).hasFDerivAt.hasFDerivWithinAt) hinj.injOn
    rw [← withDensity_apply (fun x => ENNReal.ofReal (r x)) hs, ← hr.eq, ← he, ← hv,
      ← area_integral hf.continuous hp,
      ha, ← withDensity_apply', ← hp.eq, (hf.continuous.measurableEmbedding hinj).map_apply,
      hinj.preimage_image]
  filter_upwards [h.filter_mono hr.ac.ae_le] with x hx
  exact (ENNReal.ofReal_le_ofReal_iff (hr.nn x)).mp hx

end Orient.Couple
