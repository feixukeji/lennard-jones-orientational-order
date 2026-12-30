import Order.FlowFaceSupport
import Order.FlowFaceTuple

/-! Transfer a mixed word to the numbered tuple. Every operation keeps
its place in the list, even when several operations use the same axis. -/
noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Evo.Flow.Restrict
open Thin

variable {k m n : ℕ} {J I : Finset (Fin k)} {A : Cloud} {p : Period}
  {σ : Fin k → Bits} {x : Args k} {l : List (Op k)} {r : Run} {b : ℝ} {V : Correction}

def relabel (e : Numbering J A m) (o : Fin n → Op k) (h : ∀ i, (o i).1 ∈ J) :
    Fin n → Op m := fun i => (e (.inl ⟨(o i).1,h i⟩),(o i).2)

private lemma transfer (e : Numbering J A m) (dom : ∀ a ∈ A, a.1 ∈ p.domain)
    {F : Cloud} (sub : F ⊆ A) (σ : Fin k → Bits) (V : Correction) (n : ℕ) :
    ∀ (o : Fin n → Op k) (h : ∀ i, (o i).1 ∈ J) (x : Args k) B D, Aligned e B F D →
    mixed (List.ofFn o) (face p σ J F V) x B =
      mixed (List.ofFn (relabel e o h)) (sector p V (colours e σ)) (coords e x) D := by
  induction n with
  | zero =>
    intro o h y B D ok
    rw [List.ofFn_zero,List.ofFn_zero,mixed,mixed]
    exact sector_eq dom sub ok _ _ _
  | succ n ih =>
    intro o h y B D ok
    let j : J := ⟨(o 0).1,h 0⟩
    let t := fun i : Fin n => o i.succ
    have ht : ∀ i, (t i).1 ∈ J := fun i => h i.succ
    rw [List.ofFn_succ,List.ofFn_succ]
    change mixed ((j.val,(o 0).2)::List.ofFn t) (face p σ J F V) y B =
      mixed ((e (.inl j),(o 0).2)::List.ofFn (relabel e t ht))
        (sector p V (colours e σ)) (coords e y) D
    cases (o 0).2 with
    | none =>
      exact congrArg₂ (· - ·) (ih t ht y _ _ ok) (ih t ht y _ _ (ok.erase j))
    | some d =>
      rw [mixed,mixed]
      refine congrArg (fun g : ℝ → ℝ => deriv g 0) (funext fun u => ?_)
      rw [ih t ht _ _ _ ok,coords_update,coords_old]

def word (e : Numbering J A m) (l : List (Op k)) (h : ∀ o ∈ l, o.1 ∈ J) :=
  relabel e l.get (fun i => h _ (l.get_mem i))

lemma read (e : Numbering J A m) (dom : ∀ a ∈ A, a.1 ∈ p.domain)
    {F : Cloud} (sub : F ⊆ A) (σ : Fin k → Bits) (V : Correction) (x : Args k)
    (h : ∀ o ∈ l, o.1 ∈ J) {D : Finset (Fin m)} (ok : Aligned e univ F D) :
    mixed l (face p σ J F V) x univ =
      mixed (List.ofFn (word e l h)) (sector p V (colours e σ)) (coords e x) D := by
  have u := transfer e dom sub σ V l.length l.get (fun i => h _ (l.get_mem i)) x _ _ ok
  rw [List.ofFn_get] at u
  exact u

lemma word_allowed (e : Numbering J A m) (hη : 0 < r.a.η)
    (hx : ∀ i j, i ≠ j → r.a.η < sepDist p (x i) (x j))
    (sep : separated p r.a.η (sites p σ x I ∪ A)) (dis : Disjoint (sites p σ x I) A)
    (dom : ∀ a ∈ A, a.1 ∈ p.domain) (hl : legal l) (sub : J ⊆ I)
    (h : ∀ o ∈ l, o.1 ∈ J) :
    allowed r.a.η p (coords e x) (word e l h) := by
  have incl : sites p σ x J ⊆ sites p σ x I := image_mono _ sub
  have all : sites p σ x J ∪ A ⊆ sites p σ x I ∪ A :=
    union_subset_union incl (Finset.Subset.refl _)
  have sp : separated p r.a.η (sites p σ x J ∪ A) :=
    fun _ hu _ hv => sep _ (all hu) _ (all hv)
  refine ⟨coords_sep e hη hx sp (dis.mono_left incl) dom,fun i j ne eq => hl i j ne ?_⟩
  exact congrArg Subtype.val (Sum.inl.inj (e.injective eq))

lemma word_positions (e : Numbering J A m) (x : Args k)
    (h : ∀ o ∈ l, o.1 ∈ J) :
    (List.ofFn fun i => coords e x (word e l h i).1) = positions x l := by
  have eq (i) : coords e x (word e l h i).1 = x (l.get i).1 := coords_old e x _
  simp only [eq]
  exact List.ofFn_getElem_eq_map l (fun o => x o.1)

lemma fixed_bound {o : Fin n → Op m} {y : Args m}
    (bound : periodOp r p V (n+1) b) (ok : allowed r.a.η p y o)
    (τ : Fin m → Bits) (a : Fin m) (ha : ∀ i, (o i).1 ≠ a) :
    |mixed (List.ofFn o) (sector p V τ) y univ -
      mixed (List.ofFn o) (sector p V τ) y (univ.erase a)| ≤
        b * flowTree p (y a :: List.ofFn fun i => y (o i).1) := by
  have u := bound m y τ (Fin.cons (a,none) o) ⟨ok.1,prepend ok.2 ha⟩
  rw [tree_positions,List.ofFn_cons,List.ofFn_succ,mixed] at u
  exact u

end Orient.Evo.Flow.Restrict
