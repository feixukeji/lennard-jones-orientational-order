import Order.FlowFaceTransfer

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Flow
open Thin Restrict

variable {r : Run} {p : Period} {k : ℕ} {σ : Fin k → Bits} {x : Args k}
  {I : Finset (Fin k)} {A : Cloud} {l : List (Op k)} {V : Correction} {b : ℝ}

theorem face_bound (hη : 0 < r.a.η)
    (hx : ∀ i j, i ≠ j → r.a.η < sepDist p (x i) (x j))
    (sep : separated p r.a.η (sites p σ x I ∪ A)) (dis : Disjoint (sites p σ x I) A)
    (dom : ∀ a ∈ A, a.1 ∈ p.domain) (hl : legal l) (hn : 0 ≤ b)
    (bound : periodOp r p V l.length b) :
    ∀ B, |mixed l (face p σ I A V) x B| ≤ b * flowTree p (positions x l) := by
  intro B
  let J := I ∩ B
  rw [focus]
  by_cases h : ∀ o ∈ l, o.1 ∈ J
  · let e := Fintype.equivFin (↥J ⊕ ↥A)
    have ok := word_allowed e hη hx sep dis dom hl (Finset.inter_subset_left) h
    have est := bound _ _ (colours e σ) _ ok
    rw [tree_positions,word_positions] at est
    rw [Restrict.read e dom (Finset.Subset.refl A) σ V x h (full e)]
    exact est
  push Not at h
  rw [missing h,abs_zero]
  exact mul_nonneg hn (FlowTree.pos p _).le

theorem face_insertion (hη : 0 < r.a.η)
    (hx : ∀ i j, i ≠ j → r.a.η < sepDist p (x i) (x j))
    (sep : separated p r.a.η (sites p σ x I ∪ A)) (dis : Disjoint (sites p σ x I) A)
    (dom : ∀ a ∈ A, a.1 ∈ p.domain) (hl : legal l) (hn : 0 ≤ b)
    (bound : periodOp r p V (l.length+1) b) :
    ∀ a ∈ A, ∀ B, |mixed l (face p σ I A V) x B -
      mixed l (face p σ I (A.erase a) V) x B| ≤ b * flowTree p (a.1 :: positions x l) := by
  intro a ha B
  let J := I ∩ B
  rw [focus,focus p σ I (A.erase a)]
  by_cases h : ∀ o ∈ l, o.1 ∈ J
  · let e := Fintype.equivFin (↥J ⊕ ↥A)
    let c : A := ⟨a,ha⟩
    have ok := word_allowed e hη hx sep dis dom hl (Finset.inter_subset_left) h
    have fresh (i) : (word e l h i).1 ≠ e (.inr c) := by simp [word,relabel]
    have est := fixed_bound bound ok (colours e σ) (e (.inr c)) fresh
    rw [coords_new,word_positions] at est
    rw [Restrict.read e dom (Finset.Subset.refl A) σ V x h (full e),
      Restrict.read e dom (Finset.erase_subset a A) σ V x h (remove_new e c)]
    exact est
  push Not at h
  rw [missing h,missing h,sub_self,abs_zero]
  exact mul_nonneg hn (FlowTree.pos p _).le

theorem face_delete (hη : 0 < r.a.η)
    (hx : ∀ i j, i ≠ j → r.a.η < sepDist p (x i) (x j))
    (hl : legal l) (hn : 0 ≤ b) (bound : periodOp r p V (l.length+1) b) :
    ∀ i ∈ I, (∀ o ∈ l, o.1 ≠ i) → ∀ B,
      |mixed l (face p σ I ∅ V) x B - mixed l (face p σ (I.erase i) ∅ V) x B| ≤
        b * flowTree p (x i :: positions x l) := by
  intro i _ fresh B
  have est := face_bound (I := I) (σ := σ) hη hx (old_sep hx)
    (by simp) (by simp) (legal_cons hl fresh) hn bound B
  have e : I ∩ B.erase i = I.erase i ∩ B := by
    ext j
    simp only [Finset.mem_inter,Finset.mem_erase]
    tauto
  simp only [mixed] at est
  rw [depend e (x := x) (y := x) (fun _ _ => rfl) l] at est
  exact est

end Orient.Evo.Flow
