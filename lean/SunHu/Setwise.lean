import SunHu.Reconstruct
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Weak convergence plus eventual control on small Borel sets gives
convergence of every bounded measurable test. The index at which the
bound applies is allowed to depend on the set. -/
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace SunHu.Spec

variable {E : Type*} [MeasurableSpace E]

def EventuallyDominated (Q : ℕ → Measure E) :=
  ∀ ε : ℝ≥0, 0 < ε → ∃ ν : Measure E, IsFiniteMeasure ν ∧
    ∀ A, MeasurableSet A → ∀ᶠ j in atTop, Q j A ≤ ν A + (ε:ℝ≥0∞)

theorem EventuallyDominated.subseq {Q : ℕ → Measure E} (h : EventuallyDominated Q)
    {φ : ℕ → ℕ} (t : Tendsto φ atTop atTop) : EventuallyDominated (Q ∘ φ) := by
  intro ε hp
  obtain ⟨ν,m,a⟩ := h ε hp
  exact ⟨ν,m,fun A b => t.eventually (a A b)⟩

variable {P : ProbabilityMeasure E} {Q : ℕ → ProbabilityMeasure E}

theorem lower [TopologicalSpace E] [BorelSpace E] [TopologicalSpace.MetrizableSpace E]
    [SecondCountableTopology E] (conv : Tendsto Q atTop (𝓝 P))
    (h : EventuallyDominated (fun j => (Q j:Measure E))) {A : Set E} (m : MeasurableSet A) :
    (P:Measure E) A ≤ liminf (fun j => (Q j:Measure E) A) atTop := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hp _
  obtain ⟨ν,fin,test⟩ := h (ε/2) (by positivity)
  obtain ⟨U,au,op,_,small⟩ :=
    m.exists_isOpen_sdiff_lt (measure_ne_top ν A)
      (show (↑(ε/2 : ℝ≥0) : ℝ≥0∞) ≠ 0 by positivity)
  apply (measure_mono au).trans
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto conv op).trans
  refine liminf_le_of_le (h:=?_)
  intro b hb
  apply tsub_le_iff_right.mp
  refine le_liminf_of_le (h:=?_)
  filter_upwards [hb,test _ (op.measurableSet.diff m)] with j le d
  apply tsub_le_iff_right.mpr
  apply le.trans
  have e := measure_union_le (μ:=(Q j:Measure E)) A (U \ A)
  rw [union_sdiff_self,union_eq_self_of_subset_left au] at e
  apply e.trans
  apply add_le_add_right
  apply d.trans
  apply (add_le_add_left small.le _).trans
  rw [←ENNReal.coe_add,add_halves]

theorem test_limit [TopologicalSpace E] [BorelSpace E] [TopologicalSpace.MetrizableSpace E]
    [SecondCountableTopology E] (conv : Tendsto Q atTop (𝓝 P))
    (h : EventuallyDominated (fun j => (Q j:Measure E)))
    {f : E → ℝ} (m : Measurable f) {C : ℝ} (b : ∀ x, |f x| ≤ C) :
    Tendsto (fun j => ∫ x, f x ∂(Q j:Measure E)) atTop (𝓝 (∫ x, f x ∂(P:Measure E))) := by
  let T := Icc (-C) C
  let g : E → T := fun x => ⟨f x,abs_le.mp (b x)⟩
  have mg : Measurable g := m.subtype_mk
  have push : Tendsto (fun j => (Q j).map g) atTop (𝓝 (P.map g)) := by
    apply tendsto_of_forall_isOpen_le_liminf_nat'
    intro A op
    simp only [ProbabilityMeasure.toMeasure_map,Measure.map_apply mg op.measurableSet]
    exact lower conv h (mg op.measurableSet)
  let w := BoundedContinuousFunction.mkOfCompact (⟨Subtype.val,continuous_subtype_val⟩ : C(T,ℝ))
  have e (R : ProbabilityMeasure E) : ∫ x, w x ∂(R.map g:Measure T) =
      ∫ x, f x ∂(R:Measure E) := by
    rw [ProbabilityMeasure.toMeasure_map,integral_map mg.aemeasurable
      w.continuous.measurable.aestronglyMeasurable]
    rfl
  have v := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp push w
  simp_rw [e] at v
  exact v

end SunHu.Spec

