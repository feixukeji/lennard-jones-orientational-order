import Order.EntropySpace

noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal
namespace Orient.Swap

private lemma ae_llr_of_density {Y : Type} [MeasurableSpace Y] {μ ν : Measure Y}
    [IsFiniteMeasure μ] [SigmaFinite ν] {d : Y → ℝ≥0∞}
    (hd : Measurable d) (hμ : μ = ν.withDensity d) :
    ∀ᵐ y ∂μ, llr μ ν y = Real.log (d y).toReal ∧ 0 < (d y).toReal := by
  subst μ
  apply (ae_withDensity_iff hd).2
  filter_upwards [Measure.rnDeriv_withDensity ν hd, Measure.rnDeriv_lt_top (ν.withDensity d) ν]
    with y hy hfin hne
  rw [hy] at hfin
  exact ⟨by rw [llr, hy], ENNReal.toReal_pos hne hfin.ne⟩

private lemma marginal_log_cost {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {L : Measure Z} {μ ν : Measure Y} [IsProbabilityMeasure L] [IsProbabilityMeasure ν]
    {p : Z → Y} {d : Y → ℝ≥0∞} (hp : MeasurePreserving p L μ) (hk : klDiv μ ν ≠ ∞)
    (hd : Measurable d) (hμ : μ = ν.withDensity d) :
    (∀ᵐ z ∂L, 0 < (d (p z)).toReal) ∧
    Integrable (fun z => Real.log (d (p z)).toReal) L ∧
    (klDiv μ ν).toReal = ∫ z, Real.log (d (p z)).toReal ∂L := by
  have : IsProbabilityMeasure μ := by rw [← hp.map_eq]; infer_instance
  obtain ⟨ac, hi⟩ := klDiv_ne_top_iff.mp hk
  have h := ae_llr_of_density hd hμ
  have hpos : ∀ᵐ y ∂μ, 0 < (d y).toReal := h.mono fun _ hy => hy.2
  have hlog : llr μ ν =ᵐ[μ] fun y => Real.log (d y).toReal := h.mono fun _ hy => hy.1
  refine ⟨hp.quasiMeasurePreserving.ae hpos, hp.integrable_comp_of_integrable (hi.congr hlog), ?_⟩
  rw [toReal_klDiv_of_measure_eq ac (by simp), integral_congr_ae hlog, ← hp.map_eq]
  exact integral_map hp.measurable.aemeasurable hd.ennreal_toReal.log.aestronglyMeasurable

theorem attach_cost {X A B : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
    {J : Measure (X × X)} {ρ : Measure A} {σ : Measure B}
    [IsProbabilityMeasure J] [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
    {f : X × A → ℝ≥0∞} {g : X × B → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    [IsProbabilityMeasure (attachPair J ρ σ f g)]
    (h₁ : (attachPair J ρ σ f g).map (stripOutput Prod.fst Prod.fst) = attachLaw (J.map Prod.fst) ρ f)
    (h₂ : (attachPair J ρ σ f g).map (stripOutput Prod.snd Prod.snd) = attachLaw (J.map Prod.snd) σ g)
    (k₁ : klDiv (attachLaw (J.map Prod.fst) ρ f) ((J.map Prod.fst).prod ρ) ≠ ∞)
    (k₂ : klDiv (attachLaw (J.map Prod.snd) σ g) ((J.map Prod.snd).prod σ) ≠ ∞) :
    klDiv (attachPair J ρ σ f g) (J.prod (ρ.prod σ)) =
      klDiv (attachLaw (J.map Prod.fst) ρ f) ((J.map Prod.fst).prod ρ) +
      klDiv (attachLaw (J.map Prod.snd) σ g) ((J.map Prod.snd).prod σ) := by
  let L := attachPair J ρ σ f g
  let ν := J.prod (ρ.prod σ)
  let p : (X × X) × A × B → X × A := stripOutput Prod.fst Prod.fst
  let q : (X × X) × A × B → X × B := stripOutput Prod.snd Prod.snd
  have hp : MeasurePreserving p L (attachLaw (J.map Prod.fst) ρ f) :=
    ⟨by unfold p stripOutput; fun_prop, h₁⟩
  have hq : MeasurePreserving q L (attachLaw (J.map Prod.snd) σ g) :=
    ⟨by unfold q stripOutput; fun_prop, h₂⟩
  obtain ⟨pf, ifp, ef⟩ := marginal_log_cost hp k₁ hf rfl
  obtain ⟨pg, igq, eg⟩ := marginal_log_cost hq k₂ hg rfl
  have hd : Measurable fun z => f (p z) * g (q z) :=
    (hf.comp hp.measurable).mul (hg.comp hq.measurable)
  have ac : L ≪ ν := withDensity_absolutelyContinuous ν (fun z => f (p z) * g (q z))
  have hlog : llr L ν =ᵐ[L] fun z =>
      Real.log (f (p z)).toReal + Real.log (g (q z)).toReal := by
    filter_upwards [ae_llr_of_density (μ := L) (ν := ν) hd rfl, pf, pg] with z hz hfz hgz
    rw [hz.1, ENNReal.toReal_mul, Real.log_mul hfz.ne' hgz.ne']
  have hk := klDiv_ne_top ac ((ifp.add igq).congr hlog.symm)
  apply (ENNReal.toReal_eq_toReal_iff' hk (ENNReal.add_ne_top.mpr ⟨k₁, k₂⟩)).mp
  rw [ENNReal.toReal_add k₁ k₂, toReal_klDiv_of_measure_eq ac (by simp),
    integral_congr_ae hlog, integral_add ifp igq, ef, eg]

end Orient.Swap
