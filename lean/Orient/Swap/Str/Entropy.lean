import Orient.Swap.Str.Fibre

/-! Conditional entropy under pure permutation of the remaining lists.
The coupling on the strip need not have a joint density. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Orient.Swap.Str.Fibre

variable {X Y Z A B C : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {P : Measure X} {Q : Measure Y} {J : Measure Z}
  {a : Measure A} {b : Measure B} {c : Measure C}
  [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure c]

lemma pull {μ : Measure X} {ν : Measure Y} {t : X → Y}
    (h : MeasurePreserving t μ ν) {g : Y → ℝ} (m : Measurable g) :
    (∫ x, (g ∘ t) x ∂μ) = ∫ z, g z ∂ν := by
  rw [← h.map_eq,integral_map h.measurable.aemeasurable m.aestronglyMeasurable]
  rfl

lemma pair_entropy {u : Z → X} {v : Z → Y} {f : Fibre P a} {g : Fibre Q b}
    (hu : MeasurePreserving u J P) (hv : MeasurePreserving v J Q)
    (hf : f.finite) (hg : g.finite) :
    (pair f g hu hv).finite ∧ (pair f g hu hv).ent = f.ent + g.ent := by
  have l := pair_left f g hu hv
  have r := pair_right f g hu hv
  have i := l.integrable_comp_of_integrable hf
  have k := r.integrable_comp_of_integrable hg
  have eq : (pair f g hu hv).log =ᵐ[(pair f g hu hv).law] (f.log ∘ left u) + (g.log ∘ right v) := by
    filter_upwards [l.quasiMeasurePreserving.ae f.positive,r.quasiMeasurePreserving.ae g.positive]
      with z l' r'
    exact Real.log_mul l'.ne' r'.ne'
  refine ⟨(i.add k).congr eq.symm,?_⟩
  rw [ent,integral_congr_ae eq,integral_add' i k,pull l f.log_meas,pull r g.log_meas]
  unfold ent
  ring

omit [IsFiniteMeasure a] in
private lemma ratio (f : Fibre P a) {g : X × A → ℝ} (m : Measurable g)
    (n : ∀ z, 0 ≤ g z) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : (∫⁻ z, ENNReal.ofReal (g z) ∂P.prod a) = K) :
    Integrable (fun z => g z/f.density z) f.law ∧
      (∫ z, g z/f.density z ∂f.law) ≤ K.toReal := by
  have mm := (m.div f.meas).aestronglyMeasurable (μ := f.law)
  have nn : 0 ≤ᵐ[f.law] fun z => g z/f.density z := .of_forall fun _ => div_nonneg (n _) (f.nn _)
  have le : (∫⁻ z, ENNReal.ofReal (g z/f.density z) ∂f.law) ≤ K := by
    erw [law,lintegral_withDensity_eq_lintegral_mul _ f.meas.ennreal_ofReal
      (m.div f.meas).ennreal_ofReal,← h]
    refine lintegral_mono fun z => ?_
    simp only [Pi.mul_apply,Pi.div_apply]
    rw [← ENNReal.ofReal_mul (f.nn _)]
    rcases (f.nn z).eq_or_lt with e|e
    · simp [← e]
    rw [mul_div_cancel₀ _ e.ne']
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable mm nn).mp (ne_top_of_le_ne_top hK le),?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae nn mm]
  exact ENNReal.toReal_mono hK le

lemma lower [IsProbabilityMeasure P] (f : Fibre P a) :
    ∃ d, Integrable d f.law ∧ d ≤ᵐ[f.law] f.log := by
  have h := ratio f (g := fun _ => 1) measurable_const (fun _ => zero_le_one)
    (K := (P.prod a) univ) (measure_ne_top _ _) (by simp)
  refine ⟨_,h.1.neg,?_⟩
  filter_upwards [f.positive] with z hz
  have l := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [Real.log_inv] at l
  change -(1/f.density z) ≤ Real.log (f.density z)
  rw [one_div]
  linarith

lemma normal [IsProbabilityMeasure P] (f : Fibre P a) :
    (∫⁻ z, ENNReal.ofReal (f.density z) ∂P.prod a) = 1 := by
  rw [lintegral_prod _ f.meas.ennreal_ofReal.aemeasurable,lintegral_congr_ae f.unit]
  simp

variable [IsProbabilityMeasure J]

private lemma log_pair {F : Fibre J a} (hf : F.finite)
    {s t : Z × A → ℝ} (ms : Measurable s) (mt : Measurable t)
    (ls : ∃ d, Integrable d F.law ∧ d ≤ᵐ[F.law] s)
    (lt : ∃ d, Integrable d F.law ∧ d ≤ᵐ[F.law] t)
    {g : Z × A → ℝ} (mg : Measurable g) (ng : ∀ z, 0 ≤ g z)
    (hg : (∫⁻ z, ENNReal.ofReal (g z) ∂J.prod a) = 1)
    (eq : ∀ᵐ z ∂F.law, 0 < g z ∧ s z+t z = Real.log (g z)) :
    Integrable s F.law ∧ Integrable t F.law ∧
    (∫ z, s z ∂F.law) + (∫ z, t z ∂F.law) ≤ ∫ z, F.log z ∂F.law := by
  obtain ⟨i,h⟩ := ratio F mg ng ENNReal.one_ne_top hg
  rw [ENNReal.toReal_one] at h
  have j : Integrable F.log F.law := hf
  let u := fun z => F.log z + g z/F.density z - 1
  have k : Integrable u F.law := (j.add i).sub (integrable_const 1)
  have le : ∀ᵐ z ∂F.law, s z+t z ≤ u z := by
    filter_upwards [F.positive,eq] with z hz e
    have a := Real.log_le_sub_one_of_pos (div_pos e.1 hz)
    rw [Real.log_div e.1.ne' hz.ne'] at a
    unfold u log
    linarith [e.2]
  obtain ⟨l,il,sl⟩ := ls
  obtain ⟨r,ir,tr⟩ := lt
  have si : Integrable s F.law := by
    refine (il.abs.add (k.sub ir).abs).mono' ms.aestronglyMeasurable ?_
    filter_upwards [sl,tr,le] with z a b d
    simp only [Real.norm_eq_abs,Pi.add_apply,Pi.sub_apply]
    exact abs_le.mpr ⟨by linarith [neg_le_abs (l z),abs_nonneg (u z-r z)],
      by linarith [le_abs_self (u z-r z),abs_nonneg (l z)]⟩
  have ti : Integrable t F.law := by
    refine (ir.abs.add (k.sub il).abs).mono' mt.aestronglyMeasurable ?_
    filter_upwards [sl,tr,le] with z a b d
    simp only [Real.norm_eq_abs,Pi.add_apply,Pi.sub_apply]
    exact abs_le.mpr ⟨by linarith [neg_le_abs (r z),abs_nonneg (u z-l z)],
      by linarith [le_abs_self (u z-l z),abs_nonneg (r z)]⟩
  refine ⟨si,ti,?_⟩
  have b := integral_mono_ae (si.add ti) k le
  unfold u at b
  erw [integral_add' si ti,integral_sub (j.add i) (integrable_const _),integral_add j i,
    integral_const,probReal_univ,one_smul] at b
  linarith

private lemma prob {p : Z → X} (h : MeasurePreserving p J P) : IsProbabilityMeasure P := by
  rw [← h.map_eq]
  exact (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).mpr ‹_›

lemma project {F : Fibre J a} {p : Z → X} {r : A → B}
    (hp : MeasurePreserving p J P) (hr : Measure.QuasiMeasurePreserving r a b) :
    ∃ f : Fibre P b, MeasurePreserving (Prod.map p r) F.law f.law := by
  have h := MeasureTheory.QuasiMeasurePreserving.prodMap hp.quasiMeasurePreserving hr
  have := prob hp
  have e : (F.law.map (Prod.map p r)).map Prod.fst = P := by
    rw [Measure.map_map measurable_fst h.measurable]
    exact (hp.comp F.fst).map_eq
  obtain ⟨f,hf⟩ := exists_of_ac e ((F.ac.map h.measurable).trans h.absolutelyContinuous)
  exact ⟨f,h.measurable,hf.symm⟩

private lemma pull_lower {μ : Measure Z} {p : Z → X × B} {f : Fibre P b}
    [IsProbabilityMeasure P] (h : MeasurePreserving p μ f.law) :
    ∃ d, Integrable d μ ∧ d ≤ᵐ[μ] (f.log ∘ p) := by
  obtain ⟨l,i,e⟩ := f.lower
  refine ⟨l ∘ p,h.integrable_comp_of_integrable i,?_⟩
  change ∀ᵐ z ∂μ, l (p z) ≤ f.log (p z)
  exact h.quasiMeasurePreserving.ae (p := fun z => l z ≤ f.log z) e

/-- The two mixed strips see only their own values. Entire lists outside
the strips are rearranged by `r`, including all counting coordinates. -/
theorem rearrange {F : Fibre J a} (hf : F.finite)
    {u : Z → X} {v : Z → Y} {r : A → B × C}
    (hu : MeasurePreserving u J P) (hv : MeasurePreserving v J Q)
    (hr : MeasurePreserving r a (b.prod c)) :
    ∃ (f : Fibre P b) (g : Fibre Q c),
      MeasurePreserving (Prod.map u (Prod.fst ∘ r)) F.law f.law ∧
      MeasurePreserving (Prod.map v (Prod.snd ∘ r)) F.law g.law ∧
      f.finite ∧ g.finite ∧ F.ent ≤ f.ent + g.ent := by
  have := prob hu
  have := prob hv
  obtain ⟨f,l⟩ := project (F := F) hu
    (Measure.quasiMeasurePreserving_fst.comp hr.quasiMeasurePreserving)
  obtain ⟨g,k⟩ := project (F := F) hv
    (Measure.quasiMeasurePreserving_snd.comp hr.quasiMeasurePreserving)
  let R := Prod.map (id : Z → Z) r
  have mr : Measurable R := measurable_id.prodMap hr.measurable
  have rp : (J.prod a).map R = J.prod (b.prod c) := by
    rw [← Measure.map_prod_map J a measurable_id hr.measurable,Measure.map_id,hr.map_eq]
  let G := pair f g hu hv
  have eq : (∫⁻ z, ENNReal.ofReal (G.density (R z)) ∂J.prod a) = 1 := by
    rw [← lintegral_map G.meas.ennreal_ofReal mr,rp,G.normal]
  have h := log_pair hf (f.log_meas.comp l.measurable) (g.log_meas.comp k.measurable)
    (pull_lower l) (pull_lower k) (G.meas.comp mr) (fun z => G.nn _) eq (by
      filter_upwards [l.quasiMeasurePreserving.ae f.positive,k.quasiMeasurePreserving.ae g.positive]
        with z a b
      exact ⟨mul_pos a b,(Real.log_mul a.ne' b.ne').symm⟩)
  have fi := (integrable_map_measure f.log_meas.aestronglyMeasurable
    l.measurable.aemeasurable).mpr h.1
  have gi := (integrable_map_measure g.log_meas.aestronglyMeasurable
    k.measurable.aemeasurable).mpr h.2.1
  rw [l.map_eq] at fi
  rw [k.map_eq] at gi
  refine ⟨f,g,l,k,fi,gi,?_⟩
  have z := h.2.2
  rw [pull l f.log_meas,pull k g.log_meas] at z
  unfold ent
  linarith

end Orient.Swap.Str.Fibre
