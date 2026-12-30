import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Smooth dependence under the integral, on an open set in finite
dimensions. Measurability is required only for the integrand. -/
noncomputable section
open MeasureTheory Set Filter Topology Module
open scoped ContDiff
namespace Orient.Thin

variable {α E F : Type} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {s : Set E} {f : E → α → F}

private lemma measurable_linear {g : α → E →L[ℝ] F}
    (hg : ∀ v, AEStronglyMeasurable (fun a => g a v) μ) : AEStronglyMeasurable g μ := by
  let _ : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let d := finrank ℝ E
  have hd : d = finrank ℝ (Fin d → ℝ) := (finrank_fin_fun ℝ).symm
  let e := ContinuousLinearEquiv.ofFinrankEq hd
  let e' := (e.arrowCongr (1 : F ≃L[ℝ] F)).trans (ContinuousLinearEquiv.piRing (Fin d))
  have h : AEStronglyMeasurable (fun a => e' (g a)) μ := by
    apply AEMeasurable.aestronglyMeasurable
    exact AEMeasurable.of_eval fun i => (hg (e.symm (Pi.single i 1))).aemeasurable
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using
    e'.symm.continuous.comp_aestronglyMeasurable h

private lemma measurable_param_deriv (hs : IsOpen s)
    (hm : ∀ x ∈ s, AEStronglyMeasurable (f x) μ) {x : E} (hx : x ∈ s)
    (hd : ∀ᵐ a ∂μ, DifferentiableAt ℝ (fun y => f y a) x) :
    AEStronglyMeasurable (fun a => fderiv ℝ (fun y => f y a) x) μ := by
  classical
  apply measurable_linear
  intro v
  let D := fun t : ℝ => if x + t⁻¹ • v ∈ s then t • (f (x + t⁻¹ • v) - f x) else 0
  have hl : Tendsto (fun t : ℝ => x + t⁻¹ • v) atTop (𝓝 x) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const v).const_add x
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℝ) (f := D) (fun t => ?_) ?_
  · unfold D
    split
    · next h => exact ((hm _ h).sub (hm _ hx)).const_smul _
    · exact aestronglyMeasurable_const
  filter_upwards [hd] with a ha
  refine (ha.hasFDerivAt.lim_real v).congr' ?_
  filter_upwards [hl.eventually (hs.eventually_mem hx)] with t ht
  simp only [D,ite_eq_left ht,Pi.smul_apply,Pi.sub_apply]

theorem smooth_integral_on (hs : IsOpen s)
    (hm : ∀ x ∈ s, AEStronglyMeasurable (f x) μ)
    (hd : ∀ᵐ a ∂μ, ContDiffOn ℝ ∞ (fun x => f x a) s)
    (hb : ∀ j : ℕ, ∃ B : α → ℝ, Integrable B μ ∧
      ∀ᵐ a ∂μ, ∀ x ∈ s, ‖iteratedFDeriv ℝ j (fun y => f y a) x‖ ≤ B a) :
    ContDiffOn ℝ ∞ (fun x => ∫ a, f x a ∂μ) s := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    obtain ⟨B,hB,h⟩ := hb 0
    simp only [norm_iteratedFDeriv_zero] at h
    simpa only [Nat.cast_zero,contDiffOn_zero] using continuousOn_of_dominated hm
      (fun x hx => h.mono fun _ ha => ha x hx) hB (hd.mono fun _ ha => ha.continuousOn)
  | succ n ih =>
    let D := fun (x : E) (a : α) => fderiv ℝ (fun y => f y a) x
    have h1 : ∀ᵐ a ∂μ, ∀ x ∈ s, DifferentiableAt ℝ (fun y => f y a) x :=
      hd.mono fun a ha x hx => (ha.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)
    have mD : ∀ x ∈ s, AEStronglyMeasurable (D x) μ :=
      fun x hx => measurable_param_deriv hs hm hx (h1.mono fun a ha => ha x hx)
    have hder (x) (hx : x ∈ s) :
        HasFDerivAt (fun y => ∫ a, f y a ∂μ) (∫ a, D x a ∂μ) x := by
      obtain ⟨B,hB,h⟩ := hb 0
      obtain ⟨C,hC,hc⟩ := hb 1
      simp only [norm_iteratedFDeriv_zero] at h
      simp only [norm_iteratedFDeriv_one] at hc
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := D)
        (hs.mem_nhds hx) ((hs.eventually_mem hx).mono hm)
        (hB.mono' (hm x hx) (h.mono fun a ha => ha x hx)) (mD x hx) hc hC ?_
      exact h1.mono fun a ha y hy => (ha y hy).hasFDerivAt
    rw [show ((n+1 : ℕ) : WithTop ℕ∞) = n+1 from rfl,contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx => (hder x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    refine (ih mD (hd.mono fun _ ha => ha.fderiv_of_isOpen hs (by simp)) ?_).congr
      (fun x hx => (hder x hx).fderiv)
    intro j
    obtain ⟨B,hB,h⟩ := hb (j+1)
    refine ⟨B,hB, h.mono fun a ha x hx => ?_⟩
    change ‖iteratedFDeriv ℝ j (fderiv ℝ (fun y => f y a)) x‖ ≤ B a
    rw [norm_iteratedFDeriv_fderiv]
    exact ha x hx

theorem smooth_tsum_on [Countable α] [MeasurableSingletonClass α]
    {g : α → E → ℝ} (hs : IsOpen s) (hd : ∀ a, ContDiffOn ℝ ∞ (g a) s)
    (hb : ∀ j : ℕ, ∃ B : α → ℝ, Summable B ∧
      ∀ a, ∀ x ∈ s, ‖iteratedFDeriv ℝ j (g a) x‖ ≤ B a) :
    ContDiffOn ℝ ∞ (fun x => ∑' a, g a x) s := by
  have h := smooth_integral_on (μ := Measure.count) (f := fun x a => g a x) hs
    (fun x _ => (measurable_of_countable _).aestronglyMeasurable)
    (Eventually.of_forall hd) (fun j => by
      obtain ⟨B,hB,h⟩ := hb j
      exact ⟨B,integrable_count_iff.mpr hB.norm,Eventually.of_forall h⟩)
  refine h.congr fun x hx => ?_
  obtain ⟨B,hB,h⟩ := hb 0
  have hg : Integrable (fun a => g a x) Measure.count :=
    (integrable_count_iff.mpr hB.norm).mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun a => by simpa using h a x hx)
  rw [integral_countable hg]
  simp

end Orient.Thin
