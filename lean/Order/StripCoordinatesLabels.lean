import Orient.Swap.Str.Transfer
import Orient.Swap.Loc.Near

noncomputable section
open LJ LJ.Local Finset
open scoped Classical
namespace Orient.Swap.Str.StripCoordinates
open Concrete

variable {R n : ℕ} {both o t : Bool}

lemma strips_supplied : strips R (n+1) both ⊆ supplied R o t := by
  intro v hv
  obtain ⟨lo,hi⟩ := annulus_mem.mp (mem_filter.mp (strips_in both hv)).1
  exact in_supplied lo hi

-- The tag records which field supplies the value at a given lattice site.
-- Both directions preserve the lattice site and act on the tag by the same rule.
private def route {A B C D : Finset Lattice} (stay : Lattice → Prop)
    (same : ∀ v, stay v → (v ∈ C ↔ v ∈ A) ∧ (v ∈ D ↔ v ∈ B))
    (cross : ∀ v, ¬stay v → (v ∈ C ↔ v ∈ B) ∧ (v ∈ D ↔ v ∈ A)) :
    ↥C ⊕ ↥D ≃ ↥A ⊕ ↥B where
  toFun := Sum.elim
    (fun v => if h : stay v then .inl ⟨v,(same v h).1.mp v.property⟩
      else .inr ⟨v,(cross v h).1.mp v.property⟩)
    (fun v => if h : stay v then .inr ⟨v,(same v h).2.mp v.property⟩
      else .inl ⟨v,(cross v h).2.mp v.property⟩)
  invFun := Sum.elim
    (fun v => if h : stay v then .inl ⟨v,(same v h).1.mpr v.property⟩
      else .inr ⟨v,(cross v h).2.mpr v.property⟩)
    (fun v => if h : stay v then .inr ⟨v,(same v h).2.mpr v.property⟩
      else .inl ⟨v,(cross v h).1.mpr v.property⟩)
  left_inv := by
    rintro (v|v) <;> by_cases h : stay v <;> simp [h]
  right_inv := by
    rintro (v|v) <;> by_cases h : stay v <;> simp [h]

private def stays (R k : ℕ) (both : Bool) (v : Lattice) :=
  (strip R k true).2 ≤ rad v ∨ (both = true ∧ rad v < (strip R k false).1)

private lemma off_strip (hw : 0 < width R (n+1)) {v : Lattice}
    (off : v ∉ strips R (n+1) both) (X Y : Patch) :
    exchange R (n+1) both X Y v = if stays R (n+1) both v then X v else Y v := by
  split
  · exact kept X Y ‹stays R (n+1) both v›
  next h =>
    have miss : ¬((both = true ∧ (strip R (n+1) false).1 ≤ rad v ∧
        rad v < (strip R (n+1) false).2) ∨
        ((strip R (n+1) true).1 ≤ rad v ∧ rad v < (strip R (n+1) true).2)) := by
      cases both <;> simpa [strips,bandAt,mem_ann] using off
    refine transferred X Y hw (fun yes => ?_) ?_
    · have lo := le_of_not_gt fun z => h (Or.inr ⟨yes,z⟩)
      exact le_of_not_gt fun z => miss (Or.inl ⟨yes,lo,z⟩)
    have hi := lt_of_not_ge fun z => h (Or.inl z)
    exact lt_of_not_ge fun z => miss (Or.inr ⟨z,hi⟩)

private lemma route_read {A B C D : Finset Lattice} (stay : Lattice → Prop)
    (same : ∀ v, stay v → (v ∈ C ↔ v ∈ A) ∧ (v ∈ D ↔ v ∈ B))
    (cross : ∀ v, ¬stay v → (v ∈ C ↔ v ∈ B) ∧ (v ∈ D ↔ v ∈ A))
    (X Y : Patch) :
    let e := route stay same cross
    let Z := Sum.elim (restrict A X) (restrict B Y)
    (fun i => Z (e (.inl i)),fun i => Z (e (.inr i))) =
      ((fun i : C => if stay i then X i else Y i),
       (fun i : D => if stay i then Y i else X i)) := by
  intro e Z
  apply Prod.ext <;> funext i <;> by_cases h : stay i <;> simp [e,Z,route,h,restrict]

lemma complement_labels (hw : 0 < width R (n+1)) (both : Bool) :
    let W := fun o t => supplied R o t \ strips R (n+1) both
    ∃ e : ↥(W both both) ⊕ ↥(W (!both) true) ≃ ↥(W true both) ⊕ ↥(W false true),
      ∀ X Y : Patch,
        let Z := Sum.elim (restrict (W true both) X) (restrict (W false true) Y)
        (fun i => Z (e (.inl i)),fun i => Z (e (.inr i))) =
          (restrict (W both both) (exchange R (n+1) both X Y),
           restrict (W (!both) true) (exchange R (n+1) both Y X)) := by
  intro W
  obtain ⟨inner,_,outer,top,_⟩ := bounds R n
  have endpt : (strip R (n+1) true).2 =
      (strip R (n+1) true).1 + width R (n+1) := rfl
  have same (v) (h : stays R (n+1) both v) :
      (v ∈ W both both ↔ v ∈ W true both) ∧
      (v ∈ W (!both) true ↔ v ∈ W false true) := by
    cases both
    · have lo : R ≤ rad v := by
        rcases h with h|⟨h,_⟩
        · omega
        cases h
      simp [W,supplied,lo]
    exact ⟨Iff.rfl,Iff.rfl⟩
  have cross (v) (h : ¬stays R (n+1) both v) :
      (v ∈ W both both ↔ v ∈ W false true) ∧
      (v ∈ W (!both) true ↔ v ∈ W true both) := by
    have hi := (lt_of_not_ge fun z => h (Or.inl z)).trans_le top
    cases both
    · simp [W,supplied,hi]
    have lo : R ≤ rad v := by
      have := le_of_not_gt fun z => h (Or.inr ⟨rfl,z⟩)
      omega
    simp [W,supplied,lo]
  refine ⟨route _ same cross,fun X Y => ?_⟩
  refine (route_read _ same cross X Y).trans ?_
  apply Prod.ext <;> funext i
  · exact (off_strip hw (mem_sdiff.mp i.property).2 X Y).symm
  exact (off_strip hw (mem_sdiff.mp i.property).2 Y X).symm

end Orient.Swap.Str.StripCoordinates
