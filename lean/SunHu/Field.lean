import SunHu.Sector

/-! Measurable conditional energies as functions on configurations.
Outside sums agree with the totalized series in the Gibbs definition. -/
open LJ LJ.Local LJ.Low LJ.LowStatement MeasureTheory Filter Topology Finset
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Cutoff

theorem series {ι : Type*} (f : ι → ℝ) :
    ∑' i, f i = if ∑' i, ‖f i‖ₑ = ⊤ then 0 else
      (∑' i, ENNReal.ofReal (f i)).toReal - (∑' i, ENNReal.ofReal (-f i)).toReal := by
  have a : (∑' i, ‖f i‖ₑ) ≠ ⊤ ↔ Summable f := by
    rw [tsum_enorm_ne_top_iff_summable_nnnorm,←NNReal.summable_coe]
    exact summable_norm_iff
  by_cases h : Summable f
  · rw [ite_eq_right (a.mpr h)]
    have part (g : ι → ℝ) (hg : Summable g) :
        Summable (fun i => max (g i) 0) ∧
        (∑' i, ENNReal.ofReal (g i)).toReal = ∑' i, max (g i) 0 := by
      have z (i) : 0 ≤ max (g i) 0 := le_max_right _ _
      have s : Summable (fun i => max (g i) 0) := Summable.of_nonneg_of_le z
        (fun i => max_le (le_abs_self _) (abs_nonneg _)) hg.abs
      have e (i) : ENNReal.ofReal (g i) = ENNReal.ofReal (max (g i) 0) := by simp
      refine ⟨s,?_⟩
      conv_lhs => arg 1; arg 1; ext i; rw [e]
      rw [←ENNReal.ofReal_tsum_of_nonneg z s,ENNReal.toReal_ofReal (tsum_nonneg z)]
    obtain ⟨p,q⟩ := part f h
    obtain ⟨r,s⟩ := part (fun i => -f i) h.neg
    rw [q,s,←p.tsum_sub r]
    exact tsum_congr (fun i => by grind)
  · rw [ite_eq_left (not_ne_iff.mp (mt a.mp h)),tsum_eq_zero_of_not_summable h]

theorem meas_series {α : Type*} [MeasurableSpace α] {X : α → Config} (m : Measurable X)
    {f : α → Plane → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun a => ∑' i : (X a).1, f a i.val) := by
  have aux (u : α → Plane → ℝ≥0∞) (h : Measurable (Function.uncurry u)) :
      Measurable (fun a => ∑' i : (X a).1, u a i.val) := by
    simpa only [Config.lintegral_meas] using Config.measurable_lintegral m h
  simp_rw [series]
  exact Measurable.ite (measurableSet_eq_fun (aux (fun a i => ‖f a i‖ₑ) hf.enorm)
    measurable_const) measurable_const
    ((aux (fun a i => ENNReal.ofReal (f a i)) hf.ennreal_ofReal).ennreal_toReal.sub
      (aux (fun a i => ENNReal.ofReal (-f a i)) hf.neg.ennreal_ofReal).ennreal_toReal)

theorem rsum (W : Window) {α : Type*} [MeasurableSpace α] {X : α → Config} (m : Measurable X)
    {f : α → Plane → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun a => ∑ z ∈ W.points (X a), f a z) := by
  have t := meas_series m (f:=fun a => W.carrier.indicator (f a))
    (show Measurable ((Prod.snd ⁻¹' W.carrier).indicator (Function.uncurry f))
      from hf.indicator (measurable_snd W.borel))
  convert t using 1
  funext a
  let s := (W.points (X a)).attach
  let e : W.points (X a) → (X a).1 :=
    fun z => ⟨z.val,((Window.mem_points _ _ _).mp z.2).1⟩
  have inj : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun z : (X a).1 => z.val) h)
  rw [tsum_eq_sum (s:=s.image e) (by
    intro z hz
    apply Set.indicator_of_notMem
    intro h
    let w : W.points (X a) := ⟨z.val,(Window.mem_points _ _ _).mpr ⟨z.2,h⟩⟩
    exact hz (mem_image.mpr ⟨w,mem_attach _ w,rfl⟩)),sum_image inj.injOn]
  rw [←Finset.sum_attach]
  exact sum_congr rfl fun z _ =>
    (Set.indicator_of_mem ((Window.mem_points _ _ _).mp z.2).2 _).symm

def field (p : Powers) (X : Config) (z : Plane) :=
  ∑' y : X.1, p.potential ‖z-y.val‖

def energy (p : Powers) (W : Window) (X : Config) :=
  1/2 * (∑ x ∈ W.points X, ∑ y ∈ W.points X, p.potential ‖x-y‖) +
    ∑ x ∈ W.points X, field p (X.out W.carrier) x

theorem energy_meas (p : Powers) (W : Window) : Measurable (energy p W) := by
  have v : Measurable p.potential := by unfold Powers.potential Gen.V; fun_prop
  have e := rsum W (X:=Prod.fst (α:=Config) (β:=Plane)) measurable_fst
    (f:=fun a y => p.potential ‖a.2-y‖)
    (v.comp (((measurable_snd.comp measurable_fst).sub measurable_snd).norm))
  have f := meas_series ((Config.measurable_out W.borel).comp
    (measurable_fst (β:=Plane))) (f:=fun a y => p.potential ‖a.2-y‖)
    (v.comp (((measurable_snd.comp measurable_fst).sub measurable_snd).norm))
  exact (measurable_const.mul (rsum W measurable_id
    (f:=fun X x => ∑ y ∈ W.points X, p.potential ‖x-y‖) e)).add
    (rsum W measurable_id (f:=fun X x => field p (X.out W.carrier) x) f)




variable {r : ℝ} {n k : ℕ} {v : Plane} {D : Set Plane}

theorem assembled (W : Window) (X : Config) {x : Fin k → Plane}
    (h : ∀ i, x i ∈ W.carrier) :
    W.points ((X.out W.carrier).add x) = im x ∧
      ((X.out W.carrier).add x).out W.carrier = X.out W.carrier := by
  constructor
  · ext z
    rw [Window.mem_points]
    simp only [Config.add,Config.out,Set.mem_union,Set.mem_range,
      Set.mem_sdiff,Low.im,Finset.mem_image,mem_univ,true_and]
    refine ⟨fun p => p.1.resolve_right (fun e => e.2 p.2),?_⟩
    rintro ⟨i,rfl⟩
    exact ⟨Or.inl ⟨i,rfl⟩,h _⟩
  · apply Config.ext'
    ext z
    simp only [Config.out,Config.add,Set.mem_union,Set.mem_range,Set.mem_sdiff]
    refine ⟨fun p => p.1.resolve_left ?_,fun e => ⟨Or.inr e,e.2⟩⟩
    rintro ⟨i,rfl⟩
    exact p.2 (h i)

theorem labels (p : Powers) (W : Window) (X : Config) {x : Fin k → Plane}
    (hx : Function.Injective x) (h : ∀ i, x i ∈ W.carrier) :
    energy p W ((X.out W.carrier).add x) =
      Gen.energy p.m p.n x + outerV p.m p.n x (X.out W.carrier) := by
  obtain ⟨a,b⟩ := assembled W X h
  rw [energy,a,b,←EF_im p.n_gt p.hm hx]
  congr 1
  rw [Low.im,sum_image hx.injOn]
  simp only [outerV,field,dist_eq_norm,Powers.potential]

theorem deform_meas (hr : 0 < r) (hn : 0 < n) (s : 2*‖v‖ ≤ r*den n) :
    Measurable (deform hr hn v) := by
  have c : Continuous (move r n v) := continuous_id.add ((cont hr n).smul continuous_const)
  apply Config.measurable_of_meas
  intro A ha
  have e (X : Config) : (deform hr hn v X).meas A = X.meas (move r n v ⁻¹' A) := by
    rw [←lintegral_indicator_one ha,←lintegral_indicator_one (c.measurable ha),
      Config.lintegral_meas,Config.lintegral_meas]
    exact ((Equiv.Set.image _ X.1 (bijective hr hn s).1).tsum_eq
      (fun y : (deform hr hn v X).1 => A.indicator (1 : Plane → ℝ≥0∞) y.val)).symm
  simp only [e]
  exact Config.measurable_meas_set measurable_id (measurable_snd (c.measurable ha))

theorem deform_add (hr : 0 < r) (hn : 0 < n) (v : Plane)
    (big : Metric.closedBall 0 (radius r n) ⊆ D) (X : Config) (x : Fin k → Plane) :
    deform hr hn v ((X.out D).add x) = (X.out D).add (tuple r n v x) := by
  apply Config.ext'
  change move r n v '' (Set.range x ∪ (X.out D).1) = Set.range _ ∪ (X.out D).1
  rw [Set.image_union,←Set.range_comp]
  congr 1
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    rwa [outside_fixed hr hn v big hz.2]
  · exact fun h => ⟨y,h,outside_fixed hr hn v big h.2⟩

theorem slope_small (hr : 0 < r) (hn : 0 < n)
    (s : 2*‖v‖ ≤ r*den n) (x : Plane) : |slope r n v x| ≤ 1/2 := by
  have p := dp hn
  unfold slope
  split
  next h =>
    have a := hr.trans h.1
    rw [abs_div,abs_neg,abs_of_pos (by positivity : 0 < ‖x‖*‖x‖*den n),div_le_iff₀ (by positivity)]
    apply (abs_real_inner_le_norm _ _).trans
    have g : 2*‖v‖ ≤ ‖x‖*den n := s.trans (mul_le_mul_of_nonneg_right h.1.le p.le)
    linarith [mul_le_mul_of_nonneg_left g a.le]
  next => norm_num

def shiftCost (p : Powers) (W : Window) (β : ℝ) (hr : 0 < r) (hn : 0 < n) (v : Plane)
    (X : Config) :=
  (∑ x ∈ W.points X, Real.log (1+slope r n v x)) -
    β * (energy p W (deform hr hn v X) - energy p W X)

theorem shiftCost_meas (p : Powers) (W : Window) (β : ℝ)
    (hr : 0 < r) (hn : 0 < n) (s : 2*‖v‖ ≤ r*den n) :
    Measurable (shiftCost p W β hr hn v) := by
  have a : Measurable (slope r n v) := by
    unfold slope
    apply Measurable.ite ((measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)) _ measurable_const
    fun_prop
  exact (rsum W measurable_id (f:=fun _ x => Real.log (1+slope r n v x))
      ((measurable_const.add (a.comp measurable_snd)).log)).sub
    (measurable_const.mul (((energy_meas p W).comp (deform_meas hr hn s)).sub (energy_meas p W)))

end SunHu.Cutoff

