import Order.VolumeEnergyTuples

/-! Read the same word on both tori. A nonidentity isometry is used
only for words consisting entirely of deletions. -/
noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Evo.Volume.Energy
open Thin Swap.End Flow.Restrict

variable {k m : ℕ} {d : Disc} {J B : Finset (Fin k)} {A C : Cloud}
  {l : List (Op k)} {D : Finset (Fin m)}

def delta (d : Disc) (V : Correction) (x : Args k) (σ : Fin k → Bits) (l : List (Op k))
    (B : Finset (Fin k)) :=
  mixed l (sector d.p V σ) x B - mixed l (sector d.q V σ) (d.e ∘ x) B

def cmp (d : Disc) (V : Correction) (x : Args k) (σ : Fin k → Bits) (l : List (Op k))
    (J : Finset (Fin k)) (A : Cloud) :=
  mixed l (Flow.face d.p σ J (down d.p A) V) x univ -
  mixed l (Flow.face d.q σ J (down d.q (act d.e A)) V) (d.e ∘ x) univ

def Compatible (e : Plane ≃ᵢ Plane) (l : List (Op k)) :=
  ∀ o ∈ l, o.2 = none ∨ e = IsometryEquiv.refl Plane

private lemma unwrapped {e : Numbering J A m} (h : Aligned e B C D)
    (sub : C ⊆ A) (p : Period) (f : Plane ≃ᵢ Plane)
    (σ : Fin k → Bits) (x : Args k) (V : Correction) :
    Flow.face p σ J (down p (act f C)) V (f ∘ x) B =
      sector p V (colours e σ) (f ∘ coords e x) D := by
  unfold Flow.face sector
  refine congrArg (V p) ?_
  rw [down_rep,act,image_image]
  ext a
  rw [mem_union]
  conv_rhs => rw [mem_image]
  constructor
  · rintro (ha|ha)
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨hj,hb⟩ := mem_inter.mp hi
      exact ⟨e (.inl ⟨i,hj⟩),(h.1 _).mpr hb,by
        simp only [Function.comp_apply,coords_old,colours_old,Orient.rep]⟩
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact ⟨e (.inr ⟨b,sub hb⟩),(h.2 _).mpr hb,by
      simp only [Function.comp_apply,coords_new,colours_new,Orient.rep,Swap.End.rep]⟩
  rintro ⟨i,hi,rfl⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  rcases j with j|b
  · exact Or.inl (mem_image.mpr ⟨j.val,mem_inter.mpr ⟨j.property,(h.1 j).mp hi⟩,
      by simp only [Function.comp_apply,coords_old,colours_old,Orient.rep]⟩)
  exact Or.inr (mem_image.mpr ⟨b.val,(h.2 b).mp hi,
    by simp only [Function.comp_apply,coords_new,colours_new,Orient.rep,Swap.End.rep]⟩)

private lemma transfer (e : Numbering J A m) (sub : C ⊆ A) (p : Period)
    (g : Plane ≃ᵢ Plane) (σ : Fin k → Bits) (V : Correction) (n : ℕ) :
    ∀ (o : Fin n → Op k) (h : ∀ i, (o i).1 ∈ J),
      (∀ i, (o i).2 = none ∨ g = IsometryEquiv.refl Plane) →
    ∀ (x : Args k) B D, Aligned e B C D →
    mixed (List.ofFn o) (Flow.face p σ J (down p (act g C)) V) (g ∘ x) B =
      mixed (List.ofFn (relabel e o h)) (sector p V (colours e σ)) (g ∘ coords e x) D := by
  induction n with
  | zero =>
    intro o h _ y B D ok
    rw [List.ofFn_zero,List.ofFn_zero,mixed,mixed]
    exact unwrapped ok sub _ _ _ _ _
  | succ n ih =>
    intro o h comp y B D ok
    let i : J := ⟨(o 0).1,h 0⟩
    let t := fun j : Fin n => o j.succ
    have ht : ∀ j, (t j).1 ∈ J := fun j => h j.succ
    have rec' := ih t ht (fun j => comp j.succ)
    rw [List.ofFn_succ,List.ofFn_succ]
    change mixed ((i.val,(o 0).2)::List.ofFn t) _ _ _ =
      mixed ((e (.inl i),(o 0).2)::List.ofFn (relabel e t ht)) _ _ _
    cases kind : (o 0).2 with
    | none =>
      exact congrArg₂ (· - ·) (rec' y _ _ ok) (rec' y _ _ (ok.erase i))
    | some a =>
      have eg := (comp 0).resolve_left (by rw [kind]; simp)
      subst g
      simp only [mixed,show ⇑(IsometryEquiv.refl Plane) = id from rfl,Function.id_comp] at rec' ⊢
      refine congrArg (fun f : ℝ → ℝ => deriv f 0) (funext fun r => ?_)
      rw [rec' _ _ _ ok,coords_update,coords_old]

lemma cmp_read (e : Numbering J A m) (sub : C ⊆ A) (V : Correction)
    (x : Args k) (σ : Fin k → Bits) (comp : Compatible d.e l)
    (mem : ∀ o ∈ l, o.1 ∈ J) (h : Aligned e B C D) :
    cmp d V x σ l (J ∩ B) C =
      delta d V (coords e x) (colours e σ) (List.ofFn (word e l mem)) D := by
  have left := transfer e sub d.p (IsometryEquiv.refl Plane) σ V l.length l.get
    (fun i => mem _ (l.get_mem i)) (fun _ => Or.inr rfl) x _ _ h
  have right := transfer e sub d.q d.e σ V l.length l.get
    (fun i => mem _ (l.get_mem i)) (fun i => comp _ (l.get_mem i)) x _ _ h
  have idC : act (IsometryEquiv.refl Plane) C = C := Finset.image_id
  rw [List.ofFn_get,idC,focus] at left
  rw [List.ofFn_get,focus] at right
  exact congrArg₂ (· - ·) left right

lemma cmp_full (e : Numbering J A m) (V : Correction) (x : Args k) (σ : Fin k → Bits)
    (comp : Compatible d.e l) (mem : ∀ o ∈ l, o.1 ∈ J) :
    cmp d V x σ l J A =
      delta d V (coords e x) (colours e σ) (List.ofFn (word e l mem)) univ := by
  simpa only [inter_univ] using
    cmp_read e (Finset.Subset.refl _) V x σ comp mem (full e)

lemma cmp_zero (miss : ∃ o ∈ l, o.1 ∉ J) (d : Disc) (V : Correction)
    (x : Args k) (σ : Fin k → Bits) (A : Cloud) : cmp d V x σ l J A = 0 := by
  rw [cmp,missing miss,missing miss,sub_self]

lemma cmp_sector (d : Disc) (V : Correction) (x : Args k) (σ : Fin k → Bits) (o : Op k) :
    cmp d V x σ [o] univ ∅ = difference d V x σ o := by
  have e (p : Period) : Flow.face p σ univ ∅ V = sector p V σ := by
    funext y B
    simp only [Flow.face,univ_inter,union_empty]
    rfl
  simp only [cmp,act,down_rep,image_empty,e,difference]

end Orient.Evo.Volume.Energy
