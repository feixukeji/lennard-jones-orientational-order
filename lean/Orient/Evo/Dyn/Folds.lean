import Orient.Evo.Dyn.Finite

noncomputable section
open LJ LJ.Local MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Evo.Dyn

variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

lemma cases_countable {ι : Type} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {x : α → ι} (m : Measurable x) {f : α → ι → β}
    (h : ∀ i, Measurable fun a => f a i) : Measurable fun a => f a (x a) := by
  apply pieces (D := fun i => {a | x a = i}) (fun i => m (measurableSet_singleton i))
    (fun a => ⟨x a,rfl⟩)
  intro i
  simp only [show ∀ a : {a | x a = i}, x a.val = i from fun a => a.property]
  exact (h i).comp measurable_subtype_coe

lemma fixed_pred (P : Prop) : MeasurableSet {_a : α | P} := by
  by_cases h : P <;> simp [h]

lemma exists_on {ι : Type} (I : Finset ι) {P : ι → α → Prop}
    (h : ∀ i ∈ I, MeasurableSet {a | P i a}) : MeasurableSet {a | ∃ i ∈ I, P i a} := by
  convert Finset.measurableSet_biUnion I h using 1
  ext a
  simp

lemma forall_on {ι : Type} (I : Finset ι) {P : ι → α → Prop}
    (h : ∀ i ∈ I, MeasurableSet {a | P i a}) : MeasurableSet {a | ∀ i ∈ I, P i a} := by
  simp only [ofPred_forall]
  exact Finset.measurableSet_biInter I h

namespace Many

variable {X : α → Finset β} [MeasurableEq β]

lemma card (h : Many X) : Measurable fun a => (X a).card := by
  apply h.enumerate
  intro D n x _ inj e
  simp only [e,Finset.card_image_of_injective _ (inj _),Finset.card_univ,Fintype.card_fin]
  exact measurable_const

lemma sum [AddCommMonoid γ] [MeasurableAdd₂ γ] (h : Many X) {f : α → β → γ}
    (m : ∀ (δ : Type) [MeasurableSpace δ] (g : δ → α), Measurable g →
      ∀ y : δ → β, Measurable y → Measurable fun a => f (g a) (y a)) :
    Measurable fun a => ∑ z ∈ X a, f a z := by
  apply h.enumerate
  intro D n x mx inj e
  simp only [e,Finset.sum_image (inj _).injOn]
  exact Finset.measurable_fun_sum _ fun i _ => m _ _ measurable_subtype_coe _ (mx i)

lemma prod [CommMonoid γ] [MeasurableMul₂ γ] (h : Many X) {f : α → β → γ}
    (m : ∀ (δ : Type) [MeasurableSpace δ] (g : δ → α), Measurable g →
      ∀ y : δ → β, Measurable y → Measurable fun a => f (g a) (y a)) :
    Measurable fun a => ∏ z ∈ X a, f a z := by
  apply h.enumerate
  intro D n x mx inj e
  simp only [e,Finset.prod_image (inj _).injOn]
  exact Finset.measurable_fun_prod _ fun i _ => m _ _ measurable_subtype_coe _ (mx i)

lemma powersum [AddCommMonoid γ] [MeasurableAdd₂ γ] (h : Many X)
    {f : α → Finset β → γ}
    (m : ∀ (δ : Type) [MeasurableSpace δ] (g : δ → α), Measurable g →
      ∀ Y : δ → Finset β, Many Y → Measurable fun a => f (g a) (Y a)) :
    Measurable fun a => ∑ z ∈ (X a).powerset, f a z := by
  apply h.enumerate
  intro D n x mx inj e
  have t (a : D) : ∑ z ∈ (X a.val).powerset, f a.val z =
      ∑ s : Finset (Fin n), f a.val (s.image fun i => x i a) := by
    rw [e,Finset.powerset_image,Finset.sum_image (Finset.image_injective (inj a)).injOn,
      Finset.powerset_univ]
  simp only [t]
  refine Finset.measurable_fun_sum _ fun s _ => m _ _ measurable_subtype_coe
    (fun a => s.image (fun i => x i a)) ?_
  exact (Many.const s).map fun _ _ g mg y my =>
    cases_countable (f := fun a i => x i (g a)) my fun i => (mx i).comp mg

end Many

lemma many_marks {ι : Type} [Fintype ι] {x : α → ι → Plane} (h : Measurable x) {k : ℕ}
    (w : ι → Word k) : Many fun a => marks (x a) w :=
  Many.image (x := fun i a => (x a i,bits (w i))) fun i =>
    ((measurable_pi_apply i).comp h).prodMk measurable_const

lemma points_meas {X : α → Cloud} (h : Many X) : Measurable fun a => points (X a) := by
  apply h.enumerate
  intro D n x m _ e
  have q (a : D) : points (X a.val) = LJ.Exp.cf (fun i => (x i a).1) := by
    apply Subtype.ext
    rw [e]
    ext v
    simp [points,LJ.Exp.cf]
  simp only [q]
  exact (LJ.Exp.measurable_cf n).comp (Measurable.of_eval fun i => (m i).fst)

lemma lift_listed {X : α → Cloud} (h : Many X) (p : Period) :
    Listed (fun a => Concrete.support p (X a)) := by
  have t := p.lift_measurable.comp (points_meas h)
  constructor
  · exact fun y hy => (t.prodMk hy) LJ.Exp.measurableSet_mem
  obtain ⟨ι,c,x,m,d⟩ := h.list.cover
  refine ⟨ι × Lattice,inferInstance,fun i a => p.shift i.2 + (x i.1 a).1,
    fun i => measurable_const.add (m i.1).fst,?_⟩
  intro a z hz
  simp only [Concrete.support,Period.lift,mem_iUnion,mem_range] at hz
  obtain ⟨y,⟨⟨w,hw,rfl⟩,_⟩,v,rfl⟩ := hz
  obtain ⟨i,rfl⟩ := d a hw
  exact ⟨(i,v),rfl⟩

end Orient.Evo.Dyn
