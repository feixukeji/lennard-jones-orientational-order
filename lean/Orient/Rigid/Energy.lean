import Orient.External
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! The two energies in the rigidity estimate. In particular the infimum
over the uncountable set of angles is measurable. -/
open LJ LJ.Local Set MeasureTheory Filter
noncomputable section
namespace Orient.Rigid

abbrev Op := Plane →L[ℝ] Plane
abbrev Q (θ : ℝ) : Op := (rotP θ).toContinuousLinearEquiv.toContinuousLinearMap

def loss (f : Plane → Plane) (θ : ℝ) (x : Plane) := ‖fderiv ℝ f x - Q θ‖ ^ 2
def energy (f : Plane → Plane) (x : Plane) := strain (fderiv ℝ f x)

/-- Rigidity on the domain itself. -/
def Estimate (D : Set Plane) (C : ℝ) :=
  ∀ f : Plane → Plane, (∃ K, LipschitzOnWith K f D) →
    ∃ θ, (∫ x in D, loss f θ x) ≤ C * ∫ x in D, energy f x

lemma strain_nonneg (A : Op) : 0 ≤ strain A :=
  le_ciInf (fun _ => sq_nonneg _)

lemma strain_le (A : Op) (θ : ℝ) : strain A ≤ ‖A - Q θ‖^2 :=
  ciInf_le ⟨0, by rintro _ ⟨_,rfl⟩; exact sq_nonneg _⟩ θ

lemma strain_measurable : Measurable strain := by
  apply UpperSemicontinuous.measurable
  exact upperSemicontinuous_ciInf (f := fun θ A => ‖A - Q θ‖ ^ 2)
    (fun A => ⟨0, by rintro _ ⟨_,rfl⟩; exact sq_nonneg _⟩)
    (fun θ => ((continuous_id.sub continuous_const).norm.pow 2).upperSemicontinuous)

variable {D U : Set Plane} {f : Plane → Plane}

lemma loss_nonneg (f : Plane → Plane) (θ : ℝ) (x : Plane) : 0 ≤ loss f θ x := sq_nonneg _

lemma loss_integrable (hd : Bornology.IsBounded D) (ho : IsOpen D)
    (hl : ∃ K, LipschitzOnWith K f D) (θ : ℝ) : IntegrableOn (loss f θ) D := by
  obtain ⟨K,hK⟩ := hl
  have hc : IntegrableOn (fun _ => ((K : ℝ) + 1)^2) D volume :=
    integrableOn_const hd.measure_lt_top.ne
  apply Integrable.mono' hc
  · exact (((measurable_fderiv ℝ f).sub measurable_const).norm.pow_const 2).aestronglyMeasurable
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  rw [Real.norm_of_nonneg (loss_nonneg _ _ _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (add_le_add (norm_fderiv_le_of_lipschitzOn ℝ (ho.mem_nhds hx) hK)
    (rotP θ).norm_toContinuousLinearMap.le)

lemma energy_integrable (hd : Bornology.IsBounded D) (ho : IsOpen D)
    (hl : ∃ K, LipschitzOnWith K f D) : IntegrableOn (energy f) D := by
  apply Integrable.mono' (loss_integrable hd ho hl 0)
    (strain_measurable.comp (measurable_fderiv ℝ f)).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    change ‖energy f x‖ ≤ _
    rw [Real.norm_of_nonneg (show 0 ≤ energy f x from strain_nonneg _)]
    exact strain_le _ _

lemma energy_mono (hd : Bornology.IsBounded D) (ho : IsOpen D)
    (hl : ∃ K, LipschitzOnWith K f D) (hu : U ⊆ D) :
    (∫ x in U, energy f x) ≤ ∫ x in D, energy f x :=
  setIntegral_mono_set (energy_integrable hd ho hl) (Eventually.of_forall fun _ => strain_nonneg _)
    (Eventually.of_forall hu)

lemma loss_mono (hd : Bornology.IsBounded D) (ho : IsOpen D)
    (hl : ∃ K, LipschitzOnWith K f D) (hu : U ⊆ D) (θ : ℝ) :
    (∫ x in U, loss f θ x) ≤ ∫ x in D, loss f θ x :=
  setIntegral_mono_set (loss_integrable hd ho hl θ) (Eventually.of_forall (loss_nonneg _ _))
    (Eventually.of_forall hu)

lemma op_sq_triangle (x y z : Op) : ‖x-z‖^2 ≤ 2 * ‖x-y‖^2 + 2 * ‖y-z‖^2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub x y z) 2
  linarith [sq_nonneg (‖x-y‖ - ‖y-z‖)]

lemma compare_on (hd : Bornology.IsBounded D) (ho : IsOpen D)
    (hl : ∃ K, LipschitzOnWith K f D) (a b : ℝ) :
    volume.real D * ‖Q a - Q b‖^2 ≤
      2 * (∫ x in D, loss f a x) + 2 * (∫ x in D, loss f b x) := by
  have ia := (loss_integrable hd ho hl a).const_mul (2:ℝ)
  have ib := (loss_integrable hd ho hl b).const_mul (2:ℝ)
  have ic : IntegrableOn (fun _ => ‖Q a - Q b‖^2) D volume :=
    integrableOn_const hd.measure_lt_top.ne
  have he := integral_mono ic (ia.add ib) (fun x => by
    have h := op_sq_triangle (Q a) (fderiv ℝ f x) (Q b)
    rw [norm_sub_rev (Q a) (fderiv ℝ f x)] at h
    exact h)
  simpa only [Pi.add_apply, integral_add ia ib, integral_const_mul, setIntegral_const,
    smul_eq_mul] using he

lemma change_angle (hd : Bornology.IsBounded D) (ho : IsOpen D)
    (hl : ∃ K, LipschitzOnWith K f D) (a b : ℝ) :
    (∫ x in D, loss f a x) ≤
      2 * (∫ x in D, loss f b x) + 2 * (volume.real D * ‖Q a - Q b‖^2) := by
  have ia := loss_integrable hd ho hl a
  have ib := (loss_integrable hd ho hl b).const_mul (2:ℝ)
  have ic : IntegrableOn (fun _ => 2 * ‖Q a - Q b‖^2) D volume :=
    integrableOn_const hd.measure_lt_top.ne
  have he := integral_mono ia (ib.add ic) (fun x => by
    have h := op_sq_triangle (fderiv ℝ f x) (Q b) (Q a)
    rw [norm_sub_rev (Q b)] at h
    exact h)
  simp only [Pi.add_apply, integral_add ib ic, integral_const_mul, setIntegral_const,
    smul_eq_mul] at he
  linarith

end Orient.Rigid
