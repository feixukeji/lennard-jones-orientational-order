import Orient.Swap.Str.Coupling

/-! Conditional densities relative to an arbitrary finite measure on the
remaining coordinates, allowing discrete counts and unordered particles. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Orient.Swap.Str

variable {X Y A B Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Z]
  {P : Measure X} {Q : Measure Y} {J : Measure Z} {a : Measure A} {b : Measure B}

structure Fibre (P : Measure X) (a : Measure A) where
  density : X × A → ℝ
  meas : Measurable density
  nn : ∀ z, 0 ≤ density z
  unit : ∀ᵐ x ∂P, (∫⁻ u, ENNReal.ofReal (density (x,u)) ∂a) = 1

namespace Fibre

def law (f : Fibre P a) := (P.prod a).withDensity fun z => ENNReal.ofReal (f.density z)
def log (f : Fibre P a) := fun z => Real.log (f.density z)
def finite (f : Fibre P a) := Integrable f.log f.law
def ent (f : Fibre P a) := -∫ z, f.log z ∂f.law

lemma log_meas (f : Fibre P a) : Measurable f.log := f.meas.log

lemma positive (f : Fibre P a) : ∀ᵐ z ∂f.law, 0 < f.density z := by
  rw [law,ae_withDensity_iff f.meas.ennreal_ofReal]
  exact .of_forall fun _ h => ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h)

lemma ac (f : Fibre P a) : f.law ≪ P.prod a := withDensity_absolutelyContinuous _ _

variable [IsFiniteMeasure a] [IsFiniteMeasure b]

lemma lintegral (f : Fibre P a) {g : X × A → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, g z ∂f.law) = ∫⁻ x, ∫⁻ u, ENNReal.ofReal (f.density (x,u))*g (x,u) ∂a ∂P := by
  rw [law,lintegral_withDensity_eq_lintegral_mul _ f.meas.ennreal_ofReal hg,
    lintegral_prod _ (f.meas.ennreal_ofReal.mul hg).aemeasurable]
  rfl

private lemma first {d : X × A → ℝ} (m : Measurable d) :
    ((P.prod a).withDensity fun z => ENNReal.ofReal (d z)).map Prod.fst =
    P.withDensity fun x => ∫⁻ u, ENNReal.ofReal (d (x,u)) ∂a := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  erw [lintegral_map hg measurable_fst,
    lintegral_withDensity_eq_lintegral_mul _ m.ennreal_ofReal (hg.comp measurable_fst),
    lintegral_withDensity_eq_lintegral_mul _ m.ennreal_ofReal.lintegral_prod_right' hg,
    lintegral_prod _ (m.ennreal_ofReal.mul (hg.comp measurable_fst)).aemeasurable]
  exact lintegral_congr fun x => lintegral_mul_const (g x)
    (m.ennreal_ofReal.comp ((measurable_const (a := x)).prodMk measurable_id))

lemma fst (f : Fibre P a) : MeasurePreserving Prod.fst f.law P := by
  refine ⟨measurable_fst,?_⟩
  rw [law,first f.meas]
  exact (withDensity_congr_ae (g := 1) f.unit).trans (withDensity_one)

instance (f : Fibre P a) [IsProbabilityMeasure P] : IsProbabilityMeasure f.law := by
  rw [← Measure.isProbabilityMeasure_map_iff (μ := f.law) measurable_fst.aemeasurable,
    f.fst.map_eq]
  infer_instance

lemma exists_of_ac [IsProbabilityMeasure P] {R : Measure (X × A)}
    (m : R.map Prod.fst = P) (h : R ≪ P.prod a) : ∃ f : Fibre P a, f.law = R := by
  have : IsProbabilityMeasure R := by
    rw [← Measure.isProbabilityMeasure_map_iff (μ := R) measurable_fst.aemeasurable,m]
    infer_instance
  let d := fun z => (R.rnDeriv (P.prod a) z).toReal
  have dm : Measurable d := (R.measurable_rnDeriv _).ennreal_toReal
  have e : (P.prod a).withDensity (fun z => ENNReal.ofReal (d z)) = R := by
    refine Eq.trans ?_ (R.withDensity_rnDeriv_eq _ h)
    exact withDensity_congr_ae ((R.rnDeriv_lt_top _).mono fun z hz => ENNReal.ofReal_toReal hz.ne)
  refine ⟨⟨d,dm,fun _ => ENNReal.toReal_nonneg,?_⟩,e⟩
  have eq : (P.withDensity fun x => ∫⁻ u, ENNReal.ofReal (d (x,u)) ∂a) = P.withDensity 1 := by
    rw [← first dm,e,m,withDensity_one]
  exact (withDensity_eq_iff_of_sigmaFinite dm.ennreal_ofReal.lintegral_prod_right'.aemeasurable
    measurable_one.aemeasurable).mp eq

variable {u : Z → X} {v : Z → Y}

def pair (f : Fibre P a) (g : Fibre Q b)
    (hu : MeasurePreserving u J P) (hv : MeasurePreserving v J Q) :
    Fibre J (a.prod b) where
  density z := f.density (u z.1,z.2.1) * g.density (v z.1,z.2.2)
  meas := (f.meas.comp ((hu.measurable.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd))).mul
    (g.meas.comp ((hv.measurable.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  nn _ := mul_nonneg (f.nn _) (g.nn _)
  unit := by
    filter_upwards [hu.quasiMeasurePreserving.ae f.unit,hv.quasiMeasurePreserving.ae g.unit]
      with z l r
    simp only [ENNReal.ofReal_mul (f.nn _)]
    rw [lintegral_prod_mul (f := fun i => ENNReal.ofReal (f.density (u z,i)))
      (g := fun i => ENNReal.ofReal (g.density (v z,i)))
      (by have := f.meas; fun_prop) (by have := g.meas; fun_prop)]
    exact (congrArg₂ (· * ·) l r).trans (one_mul 1)

def left (u : Z → X) (z : Z × (A × B)) := (u z.1,z.2.1)
def right (v : Z → Y) (z : Z × (A × B)) := (v z.1,z.2.2)

lemma pair_left (f : Fibre P a) (g : Fibre Q b)
    (hu : MeasurePreserving u J P) (hv : MeasurePreserving v J Q) :
    MeasurePreserving (left u) (pair f g hu hv).law f.law := by
  have m : Measurable (left (A := A) (B := B) u) :=
    (hu.measurable.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  refine ⟨m,Measure.ext_of_lintegral _ fun h hm => ?_⟩
  erw [lintegral_map hm m,(pair f g hu hv).lintegral (hm.comp m),f.lintegral hm]
  have e := lintegral_map (μ := J)
    ((f.meas.ennreal_ofReal.mul hm).lintegral_prod_right' (ν := a)) hu.measurable
  rw [hu.map_eq] at e
  erw [e]
  refine lintegral_congr_ae ?_
  filter_upwards [hv.quasiMeasurePreserving.ae g.unit] with z r
  have mf := ((f.meas.ennreal_ofReal.mul hm).comp
    ((measurable_const (a := u z)).prodMk measurable_id)).aemeasurable (μ := a)
  have mg := (g.meas.ennreal_ofReal.comp
    ((measurable_const (a := v z)).prodMk measurable_id)).aemeasurable (μ := b)
  refine Eq.trans ?_ ((lintegral_prod_mul mf mg).trans ?_)
  · refine lintegral_congr fun t => ?_
    simp only [pair,left,Function.comp_apply,id_eq,ENNReal.ofReal_mul (f.nn _),Pi.mul_apply]
    rw [mul_right_comm]
  exact (congrArg (_ * ·) r).trans (mul_one _)

lemma pair_right (f : Fibre P a) (g : Fibre Q b)
    (hu : MeasurePreserving u J P) (hv : MeasurePreserving v J Q) :
    MeasurePreserving (right v) (pair f g hu hv).law g.law := by
  have m : Measurable (right (A := A) (B := B) v) :=
    (hv.measurable.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  refine ⟨m,Measure.ext_of_lintegral _ fun h hm => ?_⟩
  erw [lintegral_map hm m,(pair f g hu hv).lintegral (hm.comp m),g.lintegral hm]
  have e := lintegral_map (μ := J)
    ((g.meas.ennreal_ofReal.mul hm).lintegral_prod_right' (ν := b)) hv.measurable
  rw [hv.map_eq] at e
  erw [e]
  refine lintegral_congr_ae ?_
  filter_upwards [hu.quasiMeasurePreserving.ae f.unit] with z l
  have mf := (f.meas.ennreal_ofReal.comp
    ((measurable_const (a := u z)).prodMk measurable_id)).aemeasurable (μ := a)
  have mg := ((g.meas.ennreal_ofReal.mul hm).comp
    ((measurable_const (a := v z)).prodMk measurable_id)).aemeasurable (μ := b)
  refine Eq.trans ?_ ((lintegral_prod_mul mf mg).trans ?_)
  · refine lintegral_congr fun t => ?_
    simp only [pair,right,Function.comp_apply,id_eq,ENNReal.ofReal_mul (f.nn _),Pi.mul_apply]
    rw [mul_assoc]
  exact (congrArg (· * _) l).trans (one_mul _)

end Fibre
end Orient.Swap.Str
