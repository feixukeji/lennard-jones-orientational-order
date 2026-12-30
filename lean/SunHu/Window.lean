import SunHu.Spacing
import LJLow.Ergo
import LJLocal.Point
import Mathlib.Probability.Kernel.MeasurableIntegral
import LJLocal.GibbsDefect
open MeasureTheory Filter Topology LJ LJ.Local Set ProbabilityTheory
open scoped ENNReal ComplexConjugate

/-! Local finite sums on unlabelled point configurations. -/
namespace SunHu

structure Window where
  carrier : Set Plane
  borel : MeasurableSet carrier
  bound : ℝ
  bounded : carrier ⊆ Metric.closedBall 0 bound

noncomputable section
namespace Window

variable (W : Window)
def points (S : Config) : Finset Plane :=
  ((S.2 W.bound).subset (inter_subset_inter_right S.1 W.bounded)).toFinset

@[simp] theorem mem_points (S : Config) (x : Plane) :
    x ∈ W.points S ↔ x ∈ S.1 ∧ x ∈ W.carrier := by
  simp [points]

theorem coe_points (S : Config) : (W.points S : Set Plane) = S.1 ∩ W.carrier := by
  ext x
  simp

theorem card (S : Config) : S.meas W.carrier = ((W.points S).card : ℝ≥0∞) := by
  rw [Config.meas_apply S W.borel, inter_comm, ← W.coe_points, Measure.count_apply_finset]

theorem measurable_card : Measurable (fun S => ((W.points S).card : ℝ)) := by
  have h : Measurable (fun S : Config => S.meas W.carrier) :=
    Config.measurable_meas_set measurable_id (measurable_snd W.borel)
  simpa only [W.card,ENNReal.toReal_natCast] using h.ennreal_toReal

theorem int_count (s : Finset Plane) (f : Plane → ℂ) :
    (∫ x in (s : Set Plane), f x ∂Measure.count) = ∑ x ∈ s, f x := by
  have hi : IntegrableOn f (↑s : Set Plane) Measure.count := by
    have a : (↑s : Set Plane) = ⋃ x ∈ s, ({x} : Set Plane) := by ext; simp
    rw [a, integrableOn_finset_iUnion]
    intro i _
    exact integrableOn_singleton (by finiteness) (by simp)
  rw [setIntegral_finset _ hi]
  simp [Measure.real]

theorem measurable_sum {g : Config × Plane → ℂ} (hg : Measurable g) :
    Measurable fun S : Config => ∑ x ∈ W.points S, g (S,x) := by
  let h := (Prod.snd ⁻¹' W.carrier : Set (Config × Plane))
  have hb : MeasurableSet h := measurable_snd W.borel
  have meas := (hg.indicator hb).stronglyMeasurable.integral_kernel_prod_right' (κ:=Config.ker)
  convert meas.measurable using 1
  funext S
  have e : (fun x => h.indicator g (S,x)) = W.carrier.indicator (fun x => g (S,x)) := by
    ext x
    by_cases hx : x ∈ W.carrier
    · simp [h,hx]
    · simp [h,hx]
  rw [e, Config.ker_apply, integral_indicator W.borel, Config.meas,
      Measure.restrict_restrict W.borel, inter_comm, ← W.coe_points, int_count]

/-- Quantifying over the particles of a random configuration is a
counting-kernel operation, also when the predicate has parameters. -/
theorem all {α : Type*} [MeasurableSpace α] {f : α → Config} (hf : Measurable f)
    {R : α → Plane → Prop} (hr : MeasurableSet {p : α × Plane | R p.1 p.2}) :
    MeasurableSet {a | ∀ x ∈ W.points (f a), R a x} := by
  let B := fun a => {x | x ∈ W.carrier ∧ ¬ R a x}
  have b : Measurable (fun a => (f a).meas (B a)) :=
    Config.measurable_meas_set hf ((measurable_snd W.borel).inter hr.compl)
  convert measurableSet_eq_fun b (measurable_const (a:=(0:ℝ≥0∞))) using 1
  ext a
  simp only [mem_ofPred_eq, W.mem_points]
  rw [←not_ne_iff,Config.meas_ne_zero_iff]
  simp only [B,mem_ofPred_eq]
  constructor
  · rintro h ⟨y,hy,hz,he⟩
    exact he (h y ⟨hy,hz⟩)
  · rintro h x ⟨hx,hy⟩
    by_contra he
    exact h ⟨x,hx,hy,he⟩

end Window

def tile (s : ℝ) : Window :=
  ⟨Local.square 0 s, measurableSet_square _ _, 2*s, square_subset_ball_zero s⟩

def ringWindow (l : ℝ) : Window :=
  ⟨Metric.closedBall 0 (1.3*l) \ {0},
   measurableSet_closedBall.diff (measurableSet_singleton _),
   1.3*l, sdiff_subset⟩

end
end SunHu
