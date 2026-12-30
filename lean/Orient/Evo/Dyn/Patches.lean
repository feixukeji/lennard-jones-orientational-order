import Orient.Evo.Dyn.Folds
import Orient.Evo.Changes

noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {α : Type} [MeasurableSpace α]

lemma tuple_listed {S : α → Set Plane} (h : Listed S) {P : α → Set Patch} (I : Finset Lattice)
    (sub : ∀ a, ∀ Y ∈ P a, (∀ i ∈ I, Y i ∈ S a) ∧ ∀ i ∉ I, Y i = 0)
    (m : ∀ y, Measurable y → MeasurableSet {a | y a ∈ P a}) : Listed P := by
  obtain ⟨ι,c,x,mx,d⟩ := h.cover
  let e := fun (f : I → ι) a i => if t : i ∈ I then x (f ⟨i,t⟩) a else 0
  refine ⟨m,I → ι,inferInstance,e,fun f => Measurable.of_eval fun i => ?_,fun a Y hY => ?_⟩
  · by_cases t : i ∈ I
    · simp only [e,t,↓reduceDIte]
      exact mx _
    simp only [e,t,↓reduceDIte]
    exact measurable_const
  have g (i : I) : ∃ j, x j a = Y i := d a ((sub a Y hY).1 _ i.property)
  choose f hf using g
  refine ⟨f,funext fun i => ?_⟩
  by_cases t : i ∈ I
  · exact (dite_eq_left t).trans (hf ⟨i,t⟩)
  exact (dite_eq_right t).trans ((sub a Y hY).2 _ t).symm

lemma injective_meas {ι β : Type} [MeasurableSpace β] [MeasurableEq β] [Countable ι]
    {y : α → ι → β} (h : ∀ i, Measurable fun a => y a i) (I : Set ι) :
    MeasurableSet {a | InjOn (y a) I} := by
  have e : {a | InjOn (y a) I} = {a | ∀ i j, (i ∈ I ∧ j ∈ I ∧ i ≠ j) → y a i ≠ y a j} := by
    ext a
    exact ⟨fun g i j d e => d.2.2 (g d.1 d.2.1 e),
      fun g _ hi _ hj e => Classical.byContradiction fun n => g _ _ ⟨hi,hj,n⟩ e⟩
  rw [e]
  exact all_meas fun i => all_meas fun j => (fixed_pred _).imp
    (measurableSet_eq_fun (h i) (h j)).compl

lemma band_finite (r : Run) (j : ℕ) : (r.band j).Finite := by
  apply ((Concrete.box (5*r.a.R j + r.a.R j / 2)).finite_toSet).subset
  exact fun _ h => mem_box.mpr h.2

lemma labels_listed (r : Run) (j : ℕ) {C : α → Cloud} (m : Many C) :
    Listed fun a => r.labels j (C a) := by
  let S := fun a => (C a).image Prod.fst
  have s : Many S := m.map (p := fun _ => Prod.fst) fun _ _ _ _ _ hy => hy.fst
  let I := (band_finite r j).toFinset
  have e (i) : i ∈ I ↔ i ∈ r.band j := Set.Finite.mem_toFinset _
  refine tuple_listed s.list I ?_ ?_
  · intro a Y h
    refine ⟨fun i hi => ?_,fun i hn => h.2.2 i (mt (e i).mpr hn)⟩
    obtain ⟨x,hx,t⟩ := h.2.1 i ((e i).mp hi)
    exact Finset.mem_image.mpr ⟨x,hx,t.symm⟩
  intro y hy
  have u (i) : Measurable fun a => y a i := (measurable_pi_apply i).comp hy
  refine (injective_meas u (r.band j)).inter ((all_meas fun i =>
    (fixed_pred (i ∈ r.band j)).imp (m.list.some (P := fun a x => y a i = x.1)
      fun _ hx => measurableSet_eq_fun (u i) hx.fst)).inter ?_)
  exact all_meas fun i => (fixed_pred (i ∉ r.band j)).imp
    (measurableSet_eq_fun (u i) measurable_const)

lemma labelled_lintegral {B : α → Set Plane}
    (bm : MeasurableSet {z : α × Plane | z.2 ∈ B z.1})
    (k : ℕ) (f : α → Cloud → ℝ≥0∞)
    (m : ∀ (δ : Type) [MeasurableSpace δ] (g : δ → α), Measurable g →
      ∀ Y : δ → Cloud, Many Y → Measurable fun a => f (g a) (Y a)) :
    Measurable fun a => integrate k (B a) (f a) := by
  refine Measurable.tsum fun n => Measurable.const_mul ?_ _
  let A := fun a => LJ.Exp.lb (Fin n) (B a)
  have s (a) : MeasurableSet (A a) := LJ.Exp.measurableSet_lb _ (measurable_prodMk_left bm)
  have q : MeasurableSet {z : α × (Fin n → Plane) | z.2 ∈ A z.1} := by
    simp only [A,LJ.Exp.mem_lb]
    refine all_meas fun i => ?_
    have d : Measurable (fun z : α × (Fin n → Plane) => (z.1,z.2 i)) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact d bm
  have t : Measurable fun z : α × (Fin n → Plane) => Dyn.total k (f z.1) z.2 :=
    Finset.measurable_fun_sum _ fun w _ => m _ _ measurable_fst _ (many_marks measurable_snd w)
  have e (a) : (∫⁻ x in A a, Dyn.total k (f a) x) =
      ∫⁻ x, {z : α × (Fin n → Plane) | z.2 ∈ A z.1}.indicator
        (fun z => Dyn.total k (f z.1) z.2) (a,x) := (lintegral_indicator (s a) _).symm
  change Measurable fun a => ∫⁻ x in A a, Dyn.total k (f a) x
  simp only [e]
  exact (t.indicator q).lintegral_prod_right'

end Orient.Evo.Dyn
