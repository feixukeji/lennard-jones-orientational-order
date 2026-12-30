import SunHu.Specification

/-! Local limits in §9.2. A sufficient condition stated with bounded
measurable local tests. The cutoff radius is sent to infinity *after*
taking the limit of the periods. -/
open LJ LJ.Local LJ.LowStatement MeasureTheory Filter Topology Set
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Spec

variable {P : Measure Config} {p : Powers} {β μ : ℝ}


def prob (p : Powers) (β μ : ℝ) (D : Set Plane) (A : Set Config) (X : Config) :=
  (kernel p β μ D X).real A

theorem finite (p : Powers) (β μ : ℝ) (D : Set Plane) (A : Set Config) (X : Config) :
    kernel p β μ D X A < ⊤ :=
  ((measure_mono (subset_univ A)).trans (mass_le _ _ _ _ _)).trans_lt ENNReal.one_lt_top

theorem prob_le (p : Powers) (β μ : ℝ) (D : Set Plane) (A : Set Config) (X : Config) :
    |prob p β μ D A X| ≤ 1 := by
  rw [prob,abs_of_nonneg measureReal_nonneg,measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top
    ((measure_mono (subset_univ A)).trans (mass_le _ _ _ _ _))).trans
      ENNReal.toReal_one.le

theorem prob_meas (p : Powers) (β μ : ℝ) {D : Set Plane} {A : Set Config}
    (m : MeasurableSet D) (h : MeasurableSet A) : Measurable (prob p β μ D A) :=
  ((Measure.measurable_coe h).comp (kernel_meas p β μ D m)).ennreal_toReal

theorem compatible [IsProbabilityMeasure P] {D : Set Plane} (m : MeasurableSet D)
    (h : ∀ A ∈ cylinders, P.real A = ∫ X, prob p β μ D A X ∂P) :
    P = P.bind (kernel p β μ D) := by
  refine Measure.ext_of_generateFrom_of_iUnion cylinders (fun _ => univ)
    cylinders_generate cylinders_inter (Set.iUnion_const _) ?_ (fun _ => measure_ne_top _ _) ?_
  · exact fun _ => ⟨MeasurableSet.univ,0,fun _ _ _ => Iff.rfl⟩
  intro A ha
  rw [Measure.bind_apply ha.1 (kernel_meas p β μ D m).aemeasurable]
  have b : (∫⁻ X, kernel p β μ D X A ∂P) < ⊤ := by
    apply lt_of_le_of_lt (b:=∫⁻ _ : Config, (1:ℝ≥0∞) ∂P)
    · exact lintegral_mono fun X => (measure_mono (subset_univ _)).trans (mass_le _ _ _ _ X)
    · simp
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) b.ne).mp
  change P.real A = _
  rw [h A ha]
  exact integral_toReal ((Measure.measurable_coe ha.1).comp
    (kernel_meas p β μ D m)).aemeasurable (ae_of_all _ (finite _ _ _ _ _))

theorem gibbs [IsProbabilityMeasure P] (t : ∀ᵐ X ∂P, Tempered X)
    (h : ∀ z s, 0 < s → ∀ A ∈ cylinders, P.real A =
      ∫ X, prob p β μ (Local.square z s) A X ∂P) : GibbsState p.m p.n β μ P := by
  refine ⟨inferInstance,t,?_⟩
  intro z s hs f hf
  have m := measurableSet_square z s
  have a := integrated p β μ _ m P hf
  rw [←compatible m (h z s hs)] at a
  exact a

def LocalLimit (Q : ℕ → Measure Config) (P : Measure Config) :=
  ∀ f : Config → ℝ, Measurable f → (∃ C, ∀ X, |f X| ≤ C) →
    (∃ r, ∀ X Y, Agrees r X Y → f X = f Y) →
    Tendsto (fun j => ∫ X, f X ∂Q j) atTop (𝓝 (∫ X, f X ∂P))

variable {Q : ℕ → Measure Config}

theorem LocalLimit.events (lim : LocalLimit Q P) {A : Set Config} (a : A ∈ cylinders) :
    Tendsto (fun j => (Q j).real A) atTop (𝓝 (P.real A)) := by
  obtain ⟨m,r,h⟩ := a
  have e := lim (A.indicator 1) (measurable_one.indicator m)
    ⟨1,fun X => by by_cases u : X ∈ A <;> simp [u]⟩
    ⟨r, fun X Y eq => by simp only [indicator,h X Y eq,Pi.one_apply]⟩
  simpa only [integral_indicator_one m] using e

theorem LocalLimit.stationary [IsProbabilityMeasure P] (lim : LocalLimit Q P)
    (s : ∀ j, Stationary (Q j)) : Stationary P := by
  refine ⟨inferInstance,stationary_extend ?_⟩
  intro A a v
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have h (j : ℕ) : (Q j).real (Config.shift v ⁻¹' A) = (Q j).real A := by
    simp only [measureReal_def,←Measure.map_apply (Config.measurable_shift' v) a.1,
      (s j).shift]
  exact tendsto_nhds_unique ((lim.events (cylinders_translate a v)).congr
    h) (lim.events a)

def truncated (p : Powers) (β μ : ℝ) (D : Set Plane) (A : Set Config) (H : ℕ)
    (X : Config) := prob p β μ D A (X.inn (Metric.closedBall 0 H))

theorem LocalLimit.fixed (lim : LocalLimit Q P) (p : Powers) (β μ : ℝ)
    {D : Set Plane} (m : MeasurableSet D) {A : Set Config} (a : MeasurableSet A) (H : ℕ) :
    Tendsto (fun j => ∫ X, truncated p β μ D A H X ∂Q j) atTop
      (𝓝 (∫ X, truncated p β μ D A H X ∂P)) := by
  apply lim _ ((prob_meas _ _ _ m a).comp (Config.measurable_inn measurableSet_closedBall))
    ⟨1,fun _ => prob_le _ _ _ _ _ _⟩
  refine ⟨H,?_⟩
  intro X Y e
  change prob p β μ D A (X.inn (Metric.closedBall 0 H)) = prob p β μ D A (Y.inn (Metric.closedBall 0 H))
  apply congrArg (prob p β μ D A)
  apply Config.ext'
  ext z
  simp only [Config.inn_carrier,mem_inter_iff,mem_closedBall_zero_iff]
  by_cases k : ‖z‖ ≤ H
  · rw [e z k]
  · simp [k]




def Truncation (P : Measure Config) (p : Powers) (β μ : ℝ) :=
  ∀ z s, 0 < s → ∀ A ∈ cylinders, ∀ᵐ X ∂P,
    Tendsto (fun H => truncated p β μ (Local.square z s) A H X) atTop
      (𝓝 (prob p β μ (Local.square z s) A X))

/-- The periodic conditional comparison, with the limits in the
order used on p.35. The threshold for j may depend on H. -/
def Comparison (Q : ℕ → Measure Config) (p : Powers) (β μ : ℝ) :=
  ∀ z s, 0 < s → ∀ A ∈ cylinders, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ H : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      |(Q j).real A - ∫ X, truncated p β μ (Local.square z s) A H X ∂Q j| ≤ ε

theorem LocalLimit.dlr [IsProbabilityMeasure P] (lim : LocalLimit Q P)
    (temper : ∀ᵐ X ∂P, Tempered X) (t : Truncation P p β μ)
    (c : Comparison Q p β μ) : GibbsState p.m p.n β μ P := by
  apply gibbs (p:=p) temper
  intro z s hs A a
  let D := Local.square z s
  let W (H : ℕ) := truncated p β μ D A H
  have b : Tendsto (fun H => ∫ X, W H X ∂P) atTop
      (𝓝 (∫ X, prob p β μ D A X ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _) ?_ (t z s hs A a)
    · intro H
      exact ((prob_meas p β μ (measurableSet_square z s) a.1).comp
        (Config.measurable_inn measurableSet_closedBall)).aestronglyMeasurable
    · exact fun H => ae_of_all _ fun X => prob_le p β μ D A (X.inn (Metric.closedBall 0 H))
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε he
  rw [zero_add]
  apply le_of_tendsto (b.const_sub (P.real A)).abs
  filter_upwards [c z s hs A a ε he] with H h
  exact le_of_tendsto ((lim.events a).sub
    (lim.fixed p β μ (measurableSet_square z s) a.1 H)).abs h

end SunHu.Spec

