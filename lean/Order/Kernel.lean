import Orient.Condition
import Mathlib.Probability.Kernel.Condexp
import Mathlib.MeasureTheory.SetAlgebra

open MeasureTheory ProbabilityTheory Filter LJ LJ.Local MeasurableSpace
namespace Orient

private lemma tail_shift_event [StandardBorelSpace Config] {m n β μ : ℝ} {P : Measure Config}
    (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hP : LJ.Exp.IsGibbs m n β μ P)
    {A : Set Config} (hA : MeasurableSet A) :
    letI := hP.prob
    ∀ᵐ S ∂P, ∀ᵐ z ∂(volume : Measure Plane),
      condExpKernel P tail S (Config.shift z ⁻¹' A) = condExpKernel P tail S A := by
  have := hP.prob
  -- Pull the tail kernel back to the joint space of samples and translations.
  let K : Kernel (Config × Plane) Config :=
    (condExpKernel P tail).comap Prod.fst ((measurable_id'' tail_le).comp measurable_fst)
  have hmeas : MeasurableSet {p : Config × Plane |
      K p (Config.shift p.2 ⁻¹' A) = K p A} := by
    have ht : MeasurableSet {q : (Config × Plane) × Config | q.2.shift q.1.2 ∈ A} :=
      (Config.measurable_shift.comp (measurable_snd.prodMk measurable_fst.snd)) hA
    exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left (κ := K) ht)
      (K.measurable_coe hA)
  refine (Measure.ae_ae_comm (p := fun S z =>
    condExpKernel P tail S (Config.shift z ⁻¹' A) = condExpKernel P tail S A) hmeas).2 ?_
  refine ae_of_all _ fun z => ?_
  have h := tail_tr hn hm hb hP ((integrable_const (μ := P) (1 : ℝ)).indicator hA) (-z)
  have he : tr (A.indicator fun _ => (1 : ℝ)) (-z) =
      (Config.shift z ⁻¹' A).indicator fun _ => (1 : ℝ) := by
    funext S
    simp only [tr, neg_neg, ← Set.indicator_comp_right, Function.comp_def]
  rw [he] at h
  filter_upwards [condExpKernel_ae_eq_condExp (μ := P) tail_le (Config.measurable_shift' z hA),
    h, condExpKernel_ae_eq_condExp (μ := P) tail_le hA] with S h₁ h₂ h₃
  rw [← measureReal_eq_measureReal_iff, h₁, h₂, h₃]

private lemma stationary_of_ae_shift {Q : Measure Config} [IsProbabilityMeasure Q]
    (h : ∀ᵐ z ∂(volume : Measure Plane), Q.map (Config.shift z) = Q) :
    Stationary Q := by
  refine ⟨inferInstance, fun z => ?_⟩
  -- Choose two invariance vectors whose difference is the prescribed vector.
  obtain ⟨v, hv, hvz⟩ :=
    (h.and ((measurePreserving_add_right volume z).quasiMeasurePreserving.ae h)).exists
  calc
    Q.map (Config.shift z) = (Q.map (Config.shift v)).map (Config.shift z) := by rw [hv]
    _ = Q.map (Config.shift (v + z)) := by
      rw [Measure.map_map (Config.measurable_shift' z) (Config.measurable_shift' v)]
      simp only [Function.comp_def, Config.shift_shift]
    _ = Q := hvz

theorem tail_law_stationary [StandardBorelSpace Config] {m n β μ : ℝ} {P : Measure Config}
    (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hP : LJ.Exp.IsGibbs m n β μ P) :
    letI := hP.prob
    ∀ᵐ S ∂P, Stationary (condExpKernel P tail S) := by
  have := hP.prob
  let C := generateSetAlgebra (countableGeneratingSet Config)
  have hc : C.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  have hgen : generateFrom C = (inferInstance : MeasurableSpace Config) :=
    generateFrom_generateSetAlgebra_eq.trans generateFrom_countableGeneratingSet
  have hmeas : ∀ A ∈ C, MeasurableSet A :=
    fun _ hA => hgen.le _ (measurableSet_generateFrom hA)
  have hπ : IsPiSystem C :=
    fun _ hA _ hB _ => isSetAlgebra_generateSetAlgebra.inter_mem hA hB
  have hall : ∀ᵐ S ∂P, ∀ A ∈ C, ∀ᵐ z ∂(volume : Measure Plane),
      condExpKernel P tail S (Config.shift z ⁻¹' A) = condExpKernel P tail S A :=
    (ae_ball_iff hc).2 fun A hA => tail_shift_event hn hm hb hP (hmeas A hA)
  filter_upwards [hall] with S hS
  apply stationary_of_ae_shift
  filter_upwards [(ae_ball_iff hc).2 hS] with z hz
  refine ext_of_generate_finite C hgen.symm hπ (fun A hA => ?_) ?_
  · rw [Measure.map_apply (Config.measurable_shift' z) (hmeas A hA), hz A hA]
  · rw [Measure.map_apply (Config.measurable_shift' z) MeasurableSet.univ, Set.preimage_univ]

end Orient
