import Orient.Evo.Dyn.Reference
import Order.RateCloud
import Order.ShiftVolume

noncomputable section
open LJ LJ.Local LJ.Exp MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

def shiftedLabels {ι : Type} (b : Period) (x : ι → Plane) (v : ι → Lattice) :=
  fun i => x i + b.shift (v i)

def liftedDensity {ι : Type} [Fintype ι] (b : Period) (z : Plane) (B : Set Plane)
    (H : Cloud → (ι → Plane) → ℝ≥0∞) (D : Cloud) (x : ι → Plane) :=
  if ∀ t ∈ D, liftAt b z t.1 ∈ B then
    ∑' v : ι → Lattice, H (up b z D) (shiftedLabels b x v)
  else 0

-- The translates of A need only cover the support. The half-open domain
-- makes the corresponding product cells disjoint even at their boundaries.
private lemma integral_translates {ι : Type} [Fintype ι] (b : Period)
    {A : Set Plane} (ma : MeasurableSet A) (sub : A ⊆ b.domain)
    {F : (ι → Plane) → ℝ≥0∞} (m : Measurable F)
    (supp : ∀ x, F x ≠ 0 → ∀ i, b.wrap (x i) ∈ A) :
    (∫⁻ x, F x) = ∫⁻ x in lb ι A, ∑' v : ι → Lattice, F (shiftedLabels b x v) := by
  let shift (v : ι → Lattice) := fun i => b.shift (v i)
  let cell (v : ι → Lattice) := (fun x => x + shift v) '' lb ι A
  have meas (v) : MeasurableSet (cell v) :=
    (measurableEmbedding_addRight (shift v)).measurableSet_image' (measurableSet_lb _ ma)
  have dis : Pairwise (Function.onFun Disjoint cell) := by
    intro v w ne
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    apply ne
    funext i
    have h : x i + b.shift (v i) = y i + b.shift (w i) := congrFun e.symm i
    exact (b.unique (sub (mem_lb.mp hx i)) (sub (mem_lb.mp hy i)) h).2
  have cover : Function.support F ⊆ ⋃ v, cell v := by
    intro x hx
    choose v hv using fun i => (b.wrap_spec (x i)).2
    exact mem_iUnion.mpr ⟨v, fun i => b.wrap (x i), mem_lb.mpr (supp x hx),
      funext fun i => (hv i).symm⟩
  have mp (v) := measurePreserving_add_right (volume : Measure (ι → Plane)) (shift v)
  change (∫⁻ x, F x) = ∫⁻ x in lb ι A, ∑' v, F (x + shift v)
  rw [← setLIntegral_eq_of_support_subset cover, lintegral_iUnion meas dis,
    lintegral_tsum (f := fun v x => F (x + shift v))
      (fun v => (m.comp (mp v).measurable).aemeasurable)]
  exact tsum_congr fun v => ((mp v).setLIntegral_comp_emb
    (measurableEmbedding_addRight (shift v)) F (lb ι A)).symm

-- For the core, the translate at liftAt is the only one that can meet B.
-- Keeping the indicator also handles tuples with no translate in B.
private lemma integral_window {ι : Type} [Fintype ι] (b : Period) (z : Plane)
    {A B : Set Plane} (ma : MeasurableSet A) (sub : A ⊆ b.domain)
    (mb : MeasurableSet B) (short : ∀ x ∈ B, ‖x-z‖ ≤ b.L/8)
    {F : (ι → Plane) → ℝ≥0∞} (m : Measurable F)
    (supp : ∀ x, F x ≠ 0 → ∀ i, b.wrap (x i) ∈ A) :
    (∫⁻ x in lb ι B, F x) =
      ∫⁻ x in lb ι A, (lb ι B).indicator F (fun i => liftAt b z (x i)) := by
  have ms := measurableSet_lb ι mb
  rw [← lintegral_indicator ms]
  refine (integral_translates b ma sub (m.indicator ms) ?_).trans ?_
  · intro x hx
    exact supp x fun h => hx (by simp [Set.indicator, h])
  refine setLIntegral_congr_fun (measurableSet_lb ι ma) fun x hx => ?_
  have dom (i) := sub (mem_lb.mp hx i)
  have lifts (i) : ∃ d, liftAt b z (x i) = x i + b.shift d := by
    obtain ⟨d, e⟩ := (b.wrap_spec (liftAt b z (x i))).2
    rw [wrap_liftAt z (dom i)] at e
    exact ⟨d, e⟩
  choose v hv using lifts
  have eq : shiftedLabels b x v = fun i => liftAt b z (x i) := funext fun i => (hv i).symm
  rw [tsum_eq_single v, eq]
  intro w ne
  apply indicator_of_notMem
  intro hw
  apply ne
  funext i
  have h := End.lift_wrap (p := b) (short _ (mem_lb.mp hw i))
  change liftAt b z (b.wrap (x i + b.shift (w i))) = x i + b.shift (w i) at h
  rw [b.wrap_shift (dom i) _, hv i] at h
  exact (b.unique (dom i) (dom i) h.symm).2

-- All colour words on a fixed tuple have the same window condition.
private lemma integral_core (k : ℕ) (b : Period) (z : Plane)
    {A B : Set Plane} (ma : MeasurableSet A) (sub : A ⊆ b.domain)
    (mb : MeasurableSet B) (short : ∀ x ∈ B, ‖x-z‖ ≤ b.L/8)
    {f : Cloud → ℝ≥0∞} (m : Evo.Dyn.Borel f)
    (supp : ∀ C, f C ≠ 0 → ∀ t ∈ C, b.wrap t.1 ∈ A) :
    integrate k B f = integrate k A (fun D =>
      if ∀ t ∈ D, liftAt b z t.1 ∈ B then f (up b z D) else 0) := by
  let g := fun D : Cloud => if ∀ t ∈ D, liftAt b z t.1 ∈ B then f (up b z D) else 0
  change (∑' n : ℕ, (n.factorial:ℝ≥0∞)⁻¹ * Evo.Dyn.labelled k (Fin n) B f) =
    ∑' n : ℕ, (n.factorial:ℝ≥0∞)⁻¹ * Evo.Dyn.labelled k (Fin n) A g
  refine tsum_congr fun n => congrArg ((n.factorial:ℝ≥0∞)⁻¹ * ·) ?_
  have mt : Measurable (Evo.Dyn.total (ι := Fin n) k f) :=
    Finset.measurable_fun_sum _ fun w _ => m _ (Evo.Dyn.many_marks measurable_id w)
  unfold Evo.Dyn.labelled
  refine (integral_window b z ma sub mb short mt ?_).trans ?_
  · intro x hx i
    by_contra out
    apply hx
    apply Finset.sum_eq_zero
    intro w _
    by_contra h
    exact out (supp _ h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  refine lintegral_congr fun x => ?_
  simp only [Set.indicator, mem_lb, Evo.Dyn.total, g, up, Evo.Dyn.marks, Finset.image_image,
    Function.comp_def, Finset.forall_mem_image, Finset.mem_univ, true_implies,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem lift_integration {ι : Type} [Fintype ι] (k : ℕ) (b : Period) (z : Plane)
    {A B : Set Plane} (ma : MeasurableSet A) (sub : A ⊆ b.domain)
    (mb : MeasurableSet B) (short : ∀ x ∈ B, ‖x-z‖ ≤ b.L/8)
    {H : Cloud → (ι → Plane) → ℝ≥0∞}
    (m : ∀ (α : Type) [MeasurableSpace α] {C : α → Cloud} {X : α → ι → Plane},
      Evo.Dyn.Many C → Measurable X → Measurable fun w => H (C w) (X w))
    (support : ∀ C x, H C x ≠ 0 →
      (∀ t ∈ C, b.wrap t.1 ∈ A) ∧ ∀ i, b.wrap (x i) ∈ A) :
    (∫⁻ x, ∫⁻ d, H (Evo.Dyn.draw d) x ∂Evo.Dyn.refMeasure k B) =
      ∫⁻ x in lb ι A, integrate k A (fun D => liftedDensity b z B H D x) := by
  let F (x : ι → Plane) := ∫⁻ d, H (Evo.Dyn.draw d) x ∂Evo.Dyn.refMeasure k B
  have mf : Measurable F := Measurable.lintegral_prod_right' (ν := Evo.Dyn.refMeasure k B)
    (f := fun w : (ι → Plane) × Evo.Dyn.Sample k => H (Evo.Dyn.draw w.2) w.1)
    (m _ (Evo.Dyn.draw_many.comp measurable_snd) measurable_fst)
  have labels (x) (hx : F x ≠ 0) (i) : b.wrap (x i) ∈ A := by
    by_contra out
    have zero (d : Evo.Dyn.Sample k) : H (Evo.Dyn.draw d) x = 0 := by
      by_contra h
      exact out ((support _ _ h).2 i)
    exact hx (by simp only [F, zero, lintegral_zero])
  refine (integral_translates b ma sub mf labels).trans (lintegral_congr fun x => ?_)
  -- Sum all supplied lifts under the reference integral, then fold the core.
  let G (v : ι → Lattice) (C : Cloud) := H C (shiftedLabels b x v)
  have mg (v) : Evo.Dyn.Borel (G v) := fun _ _ _ h => m _ h measurable_const
  have mg' : Evo.Dyn.Borel (fun C => ∑' v, G v C) :=
    fun _ _ _ h => Measurable.tsum fun v => mg v _ h
  refine (lintegral_tsum (μ := Evo.Dyn.refMeasure k B)
    (f := fun v d => G v (Evo.Dyn.draw d))
    (fun v => (mg v _ Evo.Dyn.draw_many).aemeasurable)).symm.trans ?_
  refine (Evo.Dyn.reference_apply mg' k B).trans (integral_core k b z ma sub mb short mg' ?_)
  intro C h t ht
  by_contra out
  apply h
  refine ENNReal.tsum_eq_zero.mpr fun v => ?_
  by_contra hv
  exact out ((support _ _ hv).1 t ht)

theorem lifted_meas {ι α : Type} [Fintype ι] [MeasurableSpace α] {C : α → Cloud}
    {X : α → ι → Plane} (b : Period) (z : Plane)
    {B : Set Plane} (mb : MeasurableSet B)
    {H : Cloud → (ι → Plane) → ℝ≥0∞}
    (m : ∀ (δ : Type) [MeasurableSpace δ] {D : δ → Cloud} {Y : δ → ι → Plane},
      Evo.Dyn.Many D → Measurable Y → Measurable fun w => H (D w) (Y w))
    (c : Evo.Dyn.Many C) (h : Measurable X) :
    Measurable fun w => liftedDensity b z B H (C w) (X w) := by
  have inside : MeasurableSet {w | ∀ t ∈ C w, liftAt b z t.1 ∈ B} :=
    c.list.all fun _ u => (Evo.Dyn.liftAt_meas b (measurable_const (a := z)) u.fst) mb
  have core : Evo.Dyn.Many fun w => up b z (C w) :=
    Evo.Dyn.up_many b (measurable_const (a := z)) c
  have labels (v : ι → Lattice) : Measurable fun w => shiftedLabels b (X w) v :=
    Measurable.of_eval fun i => ((measurable_pi_apply i).comp h).add_const (b.shift (v i))
  exact Measurable.ite inside (Measurable.tsum fun v => m _ core (labels v)) measurable_const

end Orient.Swap.Str
