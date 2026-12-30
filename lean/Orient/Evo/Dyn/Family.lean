import Orient.Evo.Dyn.Plain

/-! Countably parametrized sets. These allow discrete sums with a varying
index set without a measurable space of charts, or measurable choice. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Evo.Dyn

variable {α β γ ι : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

lemma all_meas [Countable ι] {P : ι → α → Prop} (h : ∀ i, MeasurableSet {a | P i a}) :
    MeasurableSet {a | ∀ i, P i a} := by
  rw [ofPred_forall]
  exact .iInter h

lemma ex_meas [Countable ι] {P : ι → α → Prop} (h : ∀ i, MeasurableSet {a | P i a}) :
    MeasurableSet {a | ∃ i, P i a} := by
  rw [ofPred_exists]
  exact .iUnion h

lemma restrict_meas {D : Set α} {P : α → Prop} (h : MeasurableSet D)
    (m : MeasurableSet {x : D | P x.val}) : MeasurableSet {a | a ∈ D ∧ P a} := by
  have e : {a | a ∈ D ∧ P a} = (Subtype.val : D → α) '' {x | P x.val} := by ext; simp [and_comm]
  rw [e]
  exact (MeasurableEmbedding.subtype_coe h).measurableSet_image' m

lemma pieces [Countable ι] {D : ι → Set α} (m : ∀ i, MeasurableSet (D i))
    (cover : ∀ a, ∃ i, a ∈ D i) {f : α → β}
    (h : ∀ i, Measurable fun a : D i => f a.val) : Measurable f := by
  intro B hb
  have e : f ⁻¹' B = {a | ∃ i, a ∈ D i ∧ f a ∈ B} := by
    ext a
    exact ⟨fun ha => (cover a).imp fun _ hi => ⟨hi,ha⟩,fun ⟨_,_,h⟩ => h⟩
  rw [e]
  exact ex_meas fun i => restrict_meas (m i) (h i hb)

structure Listed (S : α → Set β) : Prop where
  item : ∀ y : α → β, Measurable y → MeasurableSet {a | y a ∈ S a}
  cover : ∃ (ι : Type) (_ : Countable ι) (x : ι → α → β), (∀ i, Measurable (x i)) ∧
    ∀ a, S a ⊆ range (fun i => x i a)

namespace Listed
variable {S : α → Set β}

lemma some (h : Listed S) {P : α → β → Prop}
    (m : ∀ y, Measurable y → MeasurableSet {a | P a (y a)}) :
    MeasurableSet {a | ∃ y ∈ S a, P a y} := by
  obtain ⟨ι,c,x,t,e⟩ := h.cover
  have q : {a | ∃ y ∈ S a, P a y} = {a | ∃ i, x i a ∈ S a ∧ P a (x i a)} := by
    ext a
    constructor
    · rintro ⟨y,d,b⟩
      obtain ⟨i,rfl⟩ := e a d
      exact ⟨i,d,b⟩
    exact fun ⟨i,d,b⟩ => ⟨_,d,b⟩
  rw [q]
  exact ex_meas fun i => (h.item _ (t i)).inter (m _ (t i))

lemma all (h : Listed S) {P : α → β → Prop}
    (m : ∀ y, Measurable y → MeasurableSet {a | P a (y a)}) :
    MeasurableSet {a | ∀ y ∈ S a, P a y} := by
  convert (h.some (P := fun a y => ¬P a y) (fun y hy => (m y hy).compl)).compl using 1
  ext a
  simp

lemma canonical [MeasurableEq β] (h : Listed S) :
    ∃ (ι : Type) (_ : Countable ι) (x : ι → α → β) (I : α → Set ι),
      (∀ i, Measurable (x i)) ∧ (∀ i, MeasurableSet {a | i ∈ I a}) ∧
      ∀ a, BijOn (fun i => x i a) (I a) (S a) := by
  obtain ⟨ι,c,x,m,d⟩ := h.cover
  obtain ⟨k,inj⟩ := Countable.exists_injective_nat ι
  let I := fun a => {i | x i a ∈ S a ∧ ∀ j, k j < k i → x j a ≠ x i a}
  refine ⟨ι,c,x,I,m,fun i => (h.item _ (m i)).inter ?_,fun a => ⟨fun _ hi => hi.1,?_,?_⟩⟩
  · apply all_meas
    intro j
    by_cases t : k j < k i
    · simp only [t,true_implies]
      exact (measurableSet_eq_fun (m j) (m i)).compl
    simp [t]
  · intro i hi j hj e
    rcases lt_trichotomy (k i) (k j) with l|l|l
    · exact (hj.2 i l e).elim
    · exact inj l
    exact (hi.2 j l e.symm).elim
  intro y hy
  have ex : ∃ n, ∃ i, x i a = y ∧ k i = n := by
    obtain ⟨i,e⟩ := d a hy
    exact ⟨_,i,e,rfl⟩
  obtain ⟨i,rfl,hi⟩ := Nat.find_spec ex
  exact ⟨i,⟨hy,fun j l e => Nat.find_min ex (hi ▸ l) ⟨j,e,rfl⟩⟩,rfl⟩

lemma tsum [MeasurableEq β] [AddCommMonoid γ] [MeasurableAdd₂ γ] [TopologicalSpace γ]
    [TopologicalSpace.IsCompletelyPseudoMetrizableSpace γ] [SecondCountableTopology γ] [BorelSpace γ]
    (h : Listed S) {f : α → β → γ} (m : ∀ y, Measurable y → Measurable fun a => f a (y a)) :
    Measurable fun a => ∑' y : S a, f a y.val := by
  obtain ⟨ι,c,x,I,t,u,b⟩ := h.canonical
  have e (a) : (∑' y : S a, f a y.val) =
      ∑' i : ι, if i ∈ I a then f a (x i a) else 0 := by
    rw [← (b a).equiv.tsum_eq]
    exact tsum_subtype (I a) (fun i => f a (x i a))
  simp only [e]
  exact Measurable.tsum fun i => Measurable.ite (u i) (m _ (t i)) measurable_const

lemma tprod [MeasurableEq β] [CommMonoid γ] [MeasurableMul₂ γ] [TopologicalSpace γ]
    [TopologicalSpace.IsCompletelyPseudoMetrizableSpace γ] [SecondCountableTopology γ] [BorelSpace γ]
    (h : Listed S) {f : α → β → γ} (m : ∀ y, Measurable y → Measurable fun a => f a (y a)) :
    Measurable fun a => ∏' y : S a, f a y.val := by
  obtain ⟨ι,c,x,I,t,u,b⟩ := h.canonical
  have e (a) : (∏' y : S a, f a y.val) =
      ∏' i : ι, if i ∈ I a then f a (x i a) else 1 := by
    rw [← (b a).equiv.tprod_eq]
    exact tprod_subtype (I a) (fun i => f a (x i a))
  simp only [e]
  exact Measurable.tprod fun i => Measurable.ite (u i) (m _ (t i)) measurable_const

end Listed
end Orient.Evo.Dyn
