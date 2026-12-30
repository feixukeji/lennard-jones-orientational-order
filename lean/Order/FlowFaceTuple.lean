import Order.FlowFaceDefs
import Orient.Rec.Period

/-! Retained coordinates and fixed new points have disjoint sets of labels.
The coordinates at discarded labels are completely unrestricted here. -/
noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Evo.Flow.Restrict
open Thin

variable {k m : ℕ} {J : Finset (Fin k)} {A : Cloud} {p : Period}
  {σ : Fin k → Bits} {x : Args k}

abbrev Numbering (J : Finset (Fin k)) (A : Cloud) (m : ℕ) :=
  (↥J ⊕ ↥A) ≃ Fin m

def coords (e : Numbering J A m) (y : Args k) : Args m :=
  fun i => Sum.elim (fun j : J => y j.val) (fun a : A => a.val.1) (e.symm i)

def colours (e : Numbering J A m) (σ : Fin k → Bits) : Fin m → Bits :=
  fun i => Sum.elim (fun j : J => σ j.val) (fun a : A => a.val.2) (e.symm i)

variable (e : Numbering J A m)

@[simp] lemma coords_old (y : Args k) (j : J) : coords e y (e (.inl j)) = y j.val := by
  simp [coords]

@[simp] lemma coords_new (y : Args k) (a : A) : coords e y (e (.inr a)) = a.val.1 := by
  simp [coords]

@[simp] lemma colours_old (σ : Fin k → Bits) (j : J) :
    colours e σ (e (.inl j)) = σ j.val := by simp [colours]

@[simp] lemma colours_new (σ : Fin k → Bits) (a : A) :
    colours e σ (e (.inr a)) = a.val.2 := by simp [colours]

lemma coords_update (y : Args k) (j : J) (v : Plane) :
    coords e (Function.update y j.val v) =
      Function.update (coords e y) (e (.inl j)) v := by
  funext i
  obtain ⟨a,rfl⟩ := e.surjective i
  rcases a with a|a
  · by_cases h : a = j
    · subst a; simp
    have ne : a.val ≠ j.val := fun q => h (Subtype.ext q)
    have ne' : e (.inl a) ≠ e (.inl j) := fun q => h (Sum.inl.inj (e.injective q))
    rw [coords_old,Function.update_of_ne ne,Function.update_of_ne ne',coords_old]
  have ne : e (.inr a) ≠ e (.inl j) := by simp
  rw [Function.update_of_ne ne,coords_new,coords_new]

lemma coords_sep {η : ℝ} (hη : 0 < η)
    (hx : ∀ i j, i ≠ j → η < sepDist p (x i) (x j))
    (sep : separated p η (sites p σ x J ∪ A)) (dis : Disjoint (sites p σ x J) A)
    (dom : ∀ a ∈ A, a.1 ∈ p.domain) :
    ∀ i j, i ≠ j → η < sepDist p (coords e x i) (coords e x j) := by
  let tag : ↥J ⊕ ↥A → Plane × Bits :=
    Sum.elim (fun i : J => (p.wrap (x i.val),σ i.val)) (fun a : A => a.val)
  have old (i : J) : tag (.inl i) ∈ sites p σ x J := mem_image_of_mem _ i.property
  have mem (i) : tag i ∈ sites p σ x J ∪ A := by
    rcases i with i|a
    · exact mem_union_left _ (old i)
    exact mem_union_right _ a.property
  have inj : Function.Injective tag := by
    rintro (i|a) (j|b) eq
    · have h : p.wrap (x i.val) = p.wrap (x j.val) := congrArg Prod.fst eq
      by_contra ne
      have d := hx i.val j.val (fun t => ne (congrArg Sum.inl (Subtype.ext t)))
      rw [← p.sep_wrap,h,p.sep_self] at d
      exact hη.not_ge d.le
    · exact (disjoint_left.mp dis (old i) (eq.symm ▸ (show tag (.inr b) ∈ A from b.property))).elim
    · exact (disjoint_left.mp dis (old j) (eq ▸ (show tag (.inr a) ∈ A from a.property))).elim
    exact congrArg Sum.inr (Subtype.ext eq)
  have tag_eq (i) : (tag i).1 = p.wrap (coords e x (e i)) := by
    rcases i with i|a
    · rw [coords_old]; rfl
    rw [coords_new,p.wrap_of_mem (dom _ a.property)]
    rfl
  intro i j ne
  obtain ⟨u,rfl⟩ := e.surjective i
  obtain ⟨v,rfl⟩ := e.surjective j
  have d := sep _ (mem u) _ (mem v) (fun q => ne (congrArg e (inj q)))
  rwa [tag_eq,tag_eq,p.sep_wrap] at d

-- B and F specify the old and new labels remaining after deletions.
def Aligned (B : Finset (Fin k)) (F : Cloud) (D : Finset (Fin m)) :=
  (∀ i : J, e (.inl i) ∈ D ↔ i.val ∈ B) ∧
  (∀ a : A, e (.inr a) ∈ D ↔ a.val ∈ F)

lemma full : Aligned e univ A univ := by simp [Aligned]

lemma remove_new (a : A) :
    Aligned e univ (A.erase a.val) (univ.erase (e (.inr a))) := by
  constructor
  · intro i; simp
  intro b
  simp

variable {e} {B : Finset (Fin k)} {F : Cloud} {D : Finset (Fin m)}

lemma Aligned.erase (h : Aligned e B F D) (i : J) :
    Aligned e (B.erase i.val) F (D.erase (e (.inl i))) := by
  constructor
  · intro j; simp [h.1]
  intro a
  simp [h.2]

lemma sector_eq (dom : ∀ a ∈ A, a.1 ∈ p.domain) (sub : F ⊆ A)
    (h : Aligned e B F D) (σ : Fin k → Bits) (x : Args k) (V : Correction) :
    face p σ J F V x B = sector p V (colours e σ) (coords e x) D := by
  unfold face sector
  refine congrArg (V p) ?_
  ext a
  rw [mem_union,mem_image]
  constructor
  · rintro (ha|ha)
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨hj,hb⟩ := mem_inter.mp hi
      refine ⟨e (.inl ⟨i,hj⟩),(h.1 _).mpr hb,?_⟩
      rw [coords_old,colours_old]; rfl
    refine ⟨e (.inr ⟨a,sub ha⟩),(h.2 _).mpr ha,?_⟩
    simp only [rep,coords_new,colours_new,p.wrap_of_mem (dom _ (sub ha))]
  rintro ⟨i,hi,rfl⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  rcases j with j|b
  · left
    exact mem_image.mpr ⟨j.val,mem_inter.mpr ⟨j.property,(h.1 j).mp hi⟩,by
      rw [coords_old,colours_old]; rfl⟩
  right
  rw [coords_new,colours_new,rep,p.wrap_of_mem (dom _ b.property)]
  exact (h.2 b).mp hi

end Orient.Evo.Flow.Restrict
