import Orient.Evo.Dyn.Family

noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo.Dyn

variable {α β γ ι : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

def Many (X : α → Finset β) :=
  ∀ (δ : Type) [MeasurableSpace δ] (f : δ → α), Measurable f →
    Listed (fun a => (X (f a) : Set β))

variable {X Y : α → Finset β}

namespace Many

lemma list (h : Many X) : Listed fun a => (X a : Set β) := h _ id measurable_id

lemma comp (h : Many X) {f : γ → α} (hf : Measurable f) : Many fun a => X (f a) :=
  fun _ _ _ hg => h _ _ (hf.comp hg)

lemma image [MeasurableEq β] [DecidableEq β] [Fintype ι] {x : ι → α → β} (h : ∀ i, Measurable (x i)) :
    Many fun a => Finset.univ.image (fun i => x i a) := by
  intro δ _ f hf
  constructor
  · intro y hy
    simp only [Finset.mem_coe,Finset.mem_image,Finset.mem_univ,true_and]
    exact ex_meas fun i => measurableSet_eq_fun ((h i).comp hf) hy
  exact ⟨ι,inferInstance,fun i => x i ∘ f,fun i => (h i).comp hf,fun a _ b => by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp b
    exact ⟨i,rfl⟩⟩

lemma const (s : Finset β) [MeasurableEq β] : Many fun _ : α => s := by
  have e : s = Finset.univ.image (fun i : s => i.val) := by ext; simp
  simpa only [← e] using (image (x := fun i : s => fun _ : α => i.val)
    (fun i => measurable_const))

lemma union (h : Many X) (g : Many Y) [DecidableEq β] :
    Many fun a => X a ∪ Y a := by
  intro δ _ f hf
  have s := h _ f hf
  have t := g _ f hf
  constructor
  · intro y hy
    simp only [Finset.coe_union]
    exact (s.item y hy).union (t.item y hy)
  obtain ⟨ι,c,x,m,d⟩ := s.cover
  obtain ⟨κ,b,y,n,e⟩ := t.cover
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim x y,fun i => ?_,fun a z hz => ?_⟩
  · cases i with
    | inl i => exact m i
    | inr i => exact n i
  rcases Finset.mem_union.mp hz with q|q
  · obtain ⟨i,rfl⟩ := d a q
    exact ⟨Sum.inl i,rfl⟩
  obtain ⟨i,rfl⟩ := e a q
  exact ⟨Sum.inr i,rfl⟩

lemma filter (h : Many X) {P : α → β → Prop} [∀ a, DecidablePred (P a)]
    (m : ∀ (δ : Type) [MeasurableSpace δ] (f : δ → α), Measurable f →
      ∀ y : δ → β, Measurable y → MeasurableSet {a | P (f a) (y a)}) :
    Many fun a => (X a).filter (P a) := by
  intro δ _ f hf
  have s := h _ f hf
  constructor
  · intro y hy
    simp only [Finset.mem_coe,Finset.mem_filter]
    exact (s.item y hy).inter (m _ _ hf y hy)
  obtain ⟨ι,c,x,t,e⟩ := s.cover
  exact ⟨ι,c,x,t,fun a _ q => e a (Finset.mem_filter.mp q).1⟩

lemma diff (h : Many X) (g : Many Y) [DecidableEq β] : Many fun a => X a \ Y a := by
  simp only [Finset.sdiff_eq_filter]
  exact h.filter fun _ _ f hf y hy => ((g _ f hf).item y hy).compl

lemma map [MeasurableEq γ] [DecidableEq γ] (h : Many X) {p : α → β → γ}
    (m : ∀ (δ : Type) [MeasurableSpace δ] (f : δ → α), Measurable f →
      ∀ y : δ → β, Measurable y → Measurable fun a => p (f a) (y a)) :
    Many fun a => (X a).image (p a) := by
  intro δ _ f hf
  have s := h _ f hf
  constructor
  · intro y hy
    simp only [Finset.mem_coe,Finset.mem_image]
    exact s.some fun z hz => measurableSet_eq_fun (m _ _ hf z hz) hy
  obtain ⟨ι,c,x,t,e⟩ := s.cover
  refine ⟨ι,c,fun i a => p (f a) (x i a),fun i => m _ _ hf _ (t i),fun a y hy => ?_⟩
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨i,rfl⟩ := e a hz
  exact ⟨i,rfl⟩

lemma enumerate [MeasurableEq β] [DecidableEq β] (h : Many X) {f : α → γ}
    (m : ∀ (D : Set α) (n : ℕ) (x : Fin n → D → β), (∀ i, Measurable (x i)) →
      (∀ a, Function.Injective fun i => x i a) →
      (∀ a, X a.val = Finset.univ.image (fun i => x i a)) →
      Measurable fun a : D => f a.val) : Measurable f := by
  obtain ⟨ι,c,x,I,mx,mi,b⟩ := h.list.canonical
  let P := fun J : Finset ι => {a | I a = ↑J}
  have mp (J) : MeasurableSet (P J) := by
    have e : P J = {a | ∀ i, i ∈ I a ↔ i ∈ J} := by ext; simp [P,Set.ext_iff]
    rw [e]
    exact all_meas fun i => (mi i).iff (by by_cases t : i ∈ J <;> simp [t])
  have cover (a) : ∃ J, a ∈ P J := by
    have t : (I a).Finite := (X a).finite_toSet.of_injOn (b a).1 (b a).2.1
    exact ⟨t.toFinset,t.coe_toFinset.symm⟩
  refine pieces mp cover fun J => ?_
  let e := J.equivFin.symm
  have mem (a : P J) (i) : (e i).val ∈ I a.val := by
    rw [show I a.val = ↑J from a.property]; exact (e i).property
  refine m (P J) J.card (fun i a => x (e i).val a.val)
    (fun i => (mx _).comp measurable_subtype_coe)
    (fun a i j q => e.injective (Subtype.ext ((b a.val).2.1 (mem a i) (mem a j) q))) ?_
  intro a
  ext y
  constructor
  · intro hy
    obtain ⟨i,hi,rfl⟩ := (b a.val).2.2 hy
    rw [show I a.val = ↑J from a.property] at hi
    exact Finset.mem_image.mpr ⟨e.symm ⟨i,hi⟩,Finset.mem_univ _,by simp⟩
  intro hy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  exact (b a.val).1 (mem a i)

end Many
end Orient.Evo.Dyn
