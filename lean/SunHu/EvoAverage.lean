import SunHu.EvoLift

/-! Exact averaging over the fundamental window. The observed
intensity of edits equals the per-area edit rate. -/
open LJ LJ.Local MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Evo.Period

variable (p : Period)
def uniform := (volume p.W.carrier)⁻¹ • volume.restrict p.W.carrier
instance uniform_prob : IsProbabilityMeasure p.uniform := by
  refine ⟨?_⟩
  rw [uniform,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel p.vol.ne' p.finite_vol]

def randomize (X : Config) (z : Plane) := (p.extend X).shift z

theorem random_meas : Measurable (Function.uncurry p.randomize) :=
  Config.measurable_shift.comp ((p.extend_meas.comp measurable_fst).prodMk measurable_snd)

theorem phase_constant (X : Config) (F : Config → ℝ≥0∞) (v : Plane) :
    (∫⁻ z, F ((p.randomize X z).shift v) ∂p.uniform) =
      ∫⁻ z, F (p.randomize X z) ∂p.uniform := by
  have h : IsAddFundamentalDomain p.Γ ((fun z => z+v) '' p.W.carrier) volume := by
    apply p.fundamental.image_of_equiv (Equiv.addRight v)
      (measurePreserving_add_right volume (-v)).quasiMeasurePreserving (Equiv.refl _)
    intro g x
    exact add_assoc (g:Plane) x v
  let f := fun z => F (p.randomize X z)
  have a (g : p.Γ) (x : Plane) : f (g +ᵥ x) = f x := by
    change F ((p.extend X).shift ((g:Plane)+x)) = _
    rw [← Config.shift_shift,p.periodic]
    rfl
  have e := (measurePreserving_add_right volume v).setLIntegral_comp_emb
    (measurableEmbedding_addRight v) f p.W.carrier
  rw [uniform,lintegral_smul_measure,lintegral_smul_measure]
  simp only [randomize, Config.shift_shift]
  exact congrArg (fun y => (volume p.W.carrier)⁻¹ • y)
    (e.trans (h.setLIntegral_eq p.fundamental f a))

def observe (P : Measure Config) :=
  (P.prod p.uniform).map (Function.uncurry p.randomize)

theorem stationary (P : Measure Config) [IsProbabilityMeasure P] :
    Stationary (p.observe P) := by
  have m := p.random_meas
  refine ⟨⟨?_⟩,?_⟩
  · rw [observe,Measure.map_apply m MeasurableSet.univ,preimage_univ,measure_univ]
  intro v
  ext A h
  rw [←lintegral_indicator_one h,←lintegral_indicator_one h,observe,
    lintegral_map (measurable_one.indicator h) (Config.measurable_shift' v),
    lintegral_map (f:=fun X => A.indicator 1 (Config.shift v X))
      ((measurable_one.indicator h).comp (Config.measurable_shift' v)) m,
    lintegral_map (measurable_one.indicator h) m,lintegral_prod (fun w => A.indicator 1 (Config.shift v (Function.uncurry p.randomize w)))
      (((measurable_one.indicator h).comp ((Config.measurable_shift' v).comp m)).aemeasurable),
    lintegral_prod (fun w => A.indicator 1 (Function.uncurry p.randomize w)) (((measurable_one.indicator h).comp m).aemeasurable)]
  exact lintegral_congr fun X => p.phase_constant X _ _

theorem cell_average (X : Config) (A : Set Plane) (m : MeasurableSet A) :
    (∫⁻ z, (p.randomize X z).meas A ∂p.uniform) =
      (volume p.W.carrier)⁻¹ * ((p.W.points X).card * volume A) := by
  let f := A.indicator (1 : Plane → ℝ≥0∞)
  have a (z) : (p.randomize X z).meas A =
      ∑ x ∈ p.W.points X, ∑' g : p.Γ, f ((g:Plane)+x+z) := by
    rw [randomize,←lintegral_indicator_one m,Config.meas_shift,p.lift_int]
  have b (x : Plane) : (∫⁻ z in p.W.carrier, ∑' g : p.Γ, f ((g:Plane)+x+z)) = volume A := by
    have l := p.fundamental.lintegral_eq_tsum'' (fun z => f (z+x))
    rw [lintegral_add_right_eq_self,show (∫⁻ y, f y) = volume A from lintegral_indicator_one m] at l
    have u (g : p.Γ) : Measurable (fun z => f ((g:Plane)+x+z)) :=
      (measurable_one.indicator m).comp (measurable_const.add measurable_id)
    rw [lintegral_tsum (fun g => (u _).aemeasurable),l]
    apply tsum_congr
    intro g
    apply lintegral_congr
    intro z
    change f ((g:Plane)+x+z) = f ((g:Plane)+z+x)
    rw [add_right_comm]
  rw [uniform,lintegral_smul_measure,smul_eq_mul]
  simp_rw [a]
  have u (x : Plane) : Measurable (fun z => ∑' g : p.Γ, f ((g:Plane)+x+z)) :=
    Measurable.tsum fun g => (measurable_one.indicator m).comp
      ((measurable_const (a:=(g:Plane)+x)).add measurable_id)
  rw [lintegral_finsetSum _ (fun x _ => u x)]
  simp only [b,Finset.sum_const,nsmul_eq_mul]


def deltaConfig (X Y : Config) : Config :=
  ⟨(changes p.W X Y:Set Plane),fun _ => Finset.finite_toSet _ |>.subset Set.inter_subset_left⟩

theorem delta_points (X Y : Config) :
    p.W.points (p.deltaConfig X Y) = changes p.W X Y := by
  ext z
  rw [Window.mem_points]
  exact ⟨fun h => h.1,fun h => ⟨h,((change_mem _ _ _ _).mp h).1⟩⟩

theorem mem_iff (X : Config) {z : Plane} (h : z ∈ p.W.carrier) (g : p.Γ) :
    (g:Plane)+z ∈ (p.extend X).1 ↔ z ∈ X.1 := by
  constructor
  · rintro ⟨y,a,i,e⟩
    have m := (Window.mem_points _ _ _).mp a
    exact (p.canonical m.2 h e).2 ▸ m.1
  · exact fun m => ⟨z,(Window.mem_points _ _ _).mpr ⟨m,h⟩,g,rfl⟩

theorem delta_mem (X Y : Config) (x : Plane) :
    x ∈ (p.extend (p.deltaConfig X Y)).1 ↔
      ¬(x ∈ (p.extend X).1 ↔ x ∈ (p.extend Y).1) := by
  obtain ⟨g,m,_⟩ := p.tile x
  have r (S : Config) : x ∈ (p.extend S).1 ↔ (g:Plane)+x ∈ S.1 := by
    simpa only [AddSubgroup.coe_neg,neg_add_cancel_left] using p.mem_iff S m (-g)
  rw [r,r X,r Y]
  change (g:Plane)+x ∈ changes p.W X Y ↔ _
  rw [change_mem,and_iff_right m]

theorem delta_shift (X Y : Config) (W : Window) (z : Plane) :
    changes W (p.randomize X z) (p.randomize Y z) =
      W.points (p.randomize (p.deltaConfig X Y) z) := by
  ext x
  have e (S : Config) : x ∈ (p.randomize S z).1 ↔ x-z ∈ (p.extend S).1 := by
    simpa [randomize] using (p.extend S).mem_shift (x:=x-z) (z:=z)
  rw [change_mem,Window.mem_points,e,e,e,delta_mem,and_comm]

theorem edit_average (X Y : Config) (W : Window) :
    (∫⁻ z, (editCost W).d (p.randomize X z) (p.randomize Y z) ∂p.uniform) =
      (volume p.W.carrier)⁻¹ * ((editCost p.W).d X Y * volume W.carrier) := by
  have g := p.cell_average (p.deltaConfig X Y) _ W.borel
  rw [delta_points] at g
  simp_rw [measure_count,delta_shift]
  simpa only [Window.card] using g

theorem measured {X : Type*} [MeasurableSpace X] {f g : X → Config}
    (W : Window) (mf : Measurable f) (mg : Measurable g) :
    Measurable fun x => (editCost W).d (f x) (g x) := by
  have e := (editCost W).measurable.comp (mf.prodMk mg)
  simpa only [Function.comp_def,Function.uncurry] using e

theorem joint_average {X : Type*} [MeasurableSpace X] {Q : Measure (Config × X)}
    (W : Window) {o : X → Config} (m : Measurable o) :
    (∫⁻ w, (editCost W).d (p.randomize w.1.1 w.2) (p.randomize (o w.1.2) w.2) ∂Q.prod p.uniform)
      = (volume p.W.carrier)⁻¹ *
        ((∫⁻ z, (editCost p.W).d z.1 (o z.2) ∂Q) * volume W.carrier) := by
  have k : Measurable (fun w : (Config × X) × Plane =>
      (editCost W).d (p.randomize w.1.1 w.2) (p.randomize (o w.1.2) w.2)) := by
    have q : Measurable (fun w : (Config × X) × Plane => (w.1.1,w.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have r : Measurable (fun w : (Config × X) × Plane => (o w.1.2,w.2)) :=
      (m.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
    simpa only [Function.comp_def,Function.uncurry] using
      measured W (p.random_meas.comp q) (p.random_meas.comp r)
  rw [lintegral_prod _ k.aemeasurable]
  simp_rw [edit_average]
  have v := p.vol.ne'
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr v),lintegral_mul_const' _ _
    (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono W.bounded))]

end SunHu.Evo.Period

