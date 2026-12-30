import Orient.Evo.Dyn.Reference

/-! Differentiate a bounded-density pairing, including both endpoints.
Derivatives only need to exist pointwise in time. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal
namespace Orient.Evo.Dyn

abbrev unitTime := Icc (0:ℝ) 1

variable {α : Type} [MeasurableSpace α] {μ : Measure α}

lemma integral_derivative {f d : ℝ → α → ℝ} {B : α → ℝ}
    (h : ∀ a, ∀ t ∈ unitTime, HasDerivWithinAt (fun u => f u a) (d t a) unitTime t)
    (b : ∀ a, ∀ t ∈ unitTime, ‖d t a‖ ≤ B a) (m : Integrable B μ)
    (g : ∀ t ∈ unitTime, Integrable (f t) μ) {t : ℝ} (ht : t ∈ unitTime) :
    HasDerivWithinAt (fun u => ∫ a, f u a ∂μ) (∫ a, d t a ∂μ) unitTime t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let a := 𝓝[unitTime \ {t}] t
  let F := fun u x => slope (fun w => f w x) t u
  have l : ∀ᶠ u in a, u ∈ unitTime ∧ u ≠ t := self_mem_nhdsWithin
  have q : ∀ᶠ u in a, AEStronglyMeasurable (F u) μ := by
    filter_upwards [l] with u hu
    simp only [F,slope_def_field]
    exact (((g _ hu.1).sub (g _ ht)).div_const _).aestronglyMeasurable
  have z : ∀ᶠ u in a, ∀ᵐ x ∂μ, ‖F u x‖ ≤ B x := by
    filter_upwards [l] with u hu
    refine .of_forall fun x => ?_
    have s := (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (h x) (b x) ht hu.1
    rw [show F u x = _ from slope_def_field _ _ _,norm_div,
      div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hu.2))]
    exact s
  have atx : ∀ᵐ x ∂μ, Tendsto (fun u => F u x) a (𝓝 (d t x)) :=
    .of_forall fun x => hasDerivWithinAt_iff_tendsto_slope.mp (h x t ht)
  refine (tendsto_integral_filter_of_dominated_convergence B q z m atx).congr' ?_
  filter_upwards [l] with u hu
  simp only [F,slope_def_field,integral_div,integral_sub (g _ hu.1) (g _ ht)]

lemma real_integrable {f : α → ℝ≥0∞} (mf : Measurable f) (h : (∫⁻ a, f a ∂μ) ≠ ⊤)
    (fin : ∀ a, f a ≠ ⊤) : Integrable (fun a => (f a).toReal) μ := by
  apply (lintegral_ofReal_ne_top_iff_integrable mf.ennreal_toReal.aestronglyMeasurable
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)).mp
  simpa only [fun a => ENNReal.ofReal_toReal (fin a)] using h

lemma deriv_meas {f : ℝ → α → ℝ} {g : α → ℝ} {t : ℝ} (ht : t ∈ unitTime)
    (h : ∀ x, HasDerivWithinAt (fun u => f u x) (g x) unitTime t)
    (m : ∀ u ∈ unitTime, Measurable (f u)) : Measurable g := by
  have ne := (uniqueDiffOn_Icc zero_lt_one t ht).accPt
  have : (𝓝[unitTime \ {t}] t).NeBot := by
    rw [nhdsWithin,show unitTime \ {t} = {t}ᶜ ∩ unitTime by ext; simp [and_comm],
      ← inf_principal,← inf_assoc]
    exact ne
  let F := fun u x => if u ∈ unitTime then slope (fun v => f v x) t u else 0
  apply measurable_of_tendsto_metrizable' (f := F) (𝓝[unitTime \ {t}] t)
  · intro u
    by_cases hu : u ∈ unitTime
    · simp only [F,hu,↓reduceIte,slope_def_field]
      exact ((m _ hu).sub (m _ ht)).div_const _
    simp only [F,hu,↓reduceIte]
    exact measurable_const
  apply tendsto_pi_nhds.mpr
  intro x
  refine (hasDerivWithinAt_iff_tendsto_slope.mp (h x)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (ite_eq_left hu.1).symm

end Orient.Evo.Dyn
