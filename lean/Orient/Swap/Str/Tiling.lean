import Orient.Swap.Str.Pieces

/-! Only one of the two tested subdivisions is needed for the estimates.
Use the one assigning the corners to the top and bottom sides. -/
noncomputable section
open Set Orient.Concrete
open scoped Classical
namespace Orient.Swap.Str

variable {V W : Finset Lattice} {L : List (Finset Lattice)} {h a b : ℕ}

theorem Tiled.union (v : Tiled L h V) (w : Tiled L h W) (dis : Disjoint V W) :
    Tiled L h (V ∪ W) := by
  obtain ⟨B,p,test⟩ := v
  obtain ⟨C,q,check⟩ := w
  refine ⟨B ∪ C,⟨by rw [Finset.union_biUnion,p.1,q.1],?_,?_⟩,?_⟩
  · intro D hd F hf ne
    rcases Finset.mem_union.mp hd with d|d <;> rcases Finset.mem_union.mp hf with f|f
    · exact p.2.1 d f ne
    · exact dis.mono (p.sub d) (q.sub f)
    · exact dis.symm.mono (q.sub d) (p.sub f)
    exact q.2.1 d f ne
  · intro D hd
    exact (Finset.mem_union.mp hd).elim (p.2.2 D) (q.2.2 D)
  intro D hd
  exact (Finset.mem_union.mp hd).elim (test D) (check D)

def ann (a b : ℕ) := (box b).filter fun v => a ≤ rad v ∧ rad v < b

lemma mem_ann {v : Lattice} : v ∈ ann a b ↔ a ≤ rad v ∧ rad v < b := by
  rw [ann,Finset.mem_filter,box,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc,rad]
  omega

private def crossAxis (n : ℕ) := Finset.Ico (1-(n:ℤ)) n
private def slab (a b : ℕ) := Finset.Ico (a:ℤ) b

private lemma refl_mem {x : ℤ} : x ∈ reflect true (slab a b) ↔ a ≤ -x ∧ -x < b := by
  simp [reflect,slab,neg_eq_iff_eq_neg]

theorem tile_frame (hh : 0 < h) (h₁ : h ≤ a) (h₂ : a+h ≤ b)
    (tests : ∀ short : Bool, ∀ I ∈ pieces h (1-((if short then a else b : ℕ):ℤ))
        (if short then a else b : ℕ), ∀ J ∈ pieces h a b, ∀ neg,
      (if short then reflect neg J ×ˢ I else I ×ˢ reflect neg J) ∈ L) :
    Tiled L h (ann a b) := by
  have cut := division (l := a) (r := b) hh (by omega)
  have hor (neg) : Tiled L h (crossAxis b ×ˢ reflect neg (slab a b)) := by
    apply tiled_product (division hh (by omega)) (reflected cut neg)
    intro I hi H hH
    obtain ⟨J,hj,rfl⟩ := List.mem_map.mp hH
    exact tests false I hi J hj neg
  have ver (neg) : Tiled L h (reflect neg (slab a b) ×ˢ crossAxis a) := by
    apply tiled_product (reflected cut neg) (division hh (by omega))
    intro H hH I hi
    obtain ⟨J,hj,rfl⟩ := List.mem_map.mp hH
    exact tests true I hi J hj neg
  have span (x y : ℤ) : (x,y) ∈ ann a b ↔
      (x,y) ∈ ((crossAxis b ×ˢ reflect false (slab a b)) ∪
        (crossAxis b ×ˢ reflect true (slab a b))) ∪
      ((reflect false (slab a b) ×ˢ crossAxis a) ∪
        (reflect true (slab a b) ×ˢ crossAxis a)) := by
    simp only [mem_ann,rad,Finset.mem_union,Finset.mem_product,refl_mem,
      show reflect false (slab a b) = Finset.Ico (a:ℤ) b from rfl,crossAxis,Finset.mem_Ico]
    omega
  rw [show ann a b = ((crossAxis b ×ˢ reflect false (slab a b)) ∪
        (crossAxis b ×ˢ reflect true (slab a b))) ∪
      ((reflect false (slab a b) ×ˢ crossAxis a) ∪
        (reflect true (slab a b) ×ˢ crossAxis a)) from Finset.ext fun ⟨x,y⟩ => span x y]
  refine ((hor false).union (hor true) ?_).union ((ver false).union (ver true) ?_) ?_
  all_goals
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y⟩ p q
    simp only [Finset.mem_union,Finset.mem_product,refl_mem,
      show reflect false (slab a b) = Finset.Ico (a:ℤ) b from rfl,crossAxis,Finset.mem_Ico] at p q
    omega

def bandAt (R k : ℕ) (side : Bool) := ann (strip R k side).1 (strip R k side).2

variable {R k : ℕ} {A : Params}

lemma mesh_le (A : Params) (R k : ℕ) : mesh A R k ≤ width R k := Nat.div_le_self _ _

theorem tile_band (side : Bool) (hh : 0 < mesh A R k)
    (low : mesh A R k ≤ (strip R k side).1) :
    Tiled (rectangles A R k) (mesh A R k) (bandAt R k side) := by
  apply tile_frame hh low
  · exact Nat.add_le_add_left (mesh_le A R k) _
  intro short I hi J hj neg
  let d := strip R k side
  have e : (((if short then d.1 else d.2):ℕ):ℤ) =
      (if short then (d.1:ℤ) else (d.2:ℤ)) := by split <;> rfl
  rw [e] at hi
  rw [rectangles]
  refine List.mem_flatMap.mpr ⟨side,by cases side <;> simp,List.mem_flatMap.mpr
    ⟨short,by cases short <;> simp,List.mem_flatMap.mpr ⟨I,hi,List.mem_flatMap.mpr
      ⟨J,hj,List.mem_flatMap.mpr ⟨neg,by cases neg <;> simp,?_⟩⟩⟩⟩⟩
  exact List.mem_cons_self

theorem tile_pair (hh : 0 < mesh A R k)
    (low : mesh A R k ≤ (strip R k false).1)
    (sep : (strip R k false).2 ≤ (strip R k true).1) :
    Tiled (rectangles A R k) (mesh A R k) (bandAt R k false ∪ bandAt R k true) := by
  have i : (strip R k false).1 ≤ (strip R k false).2 := Nat.le_add_right _ _
  refine (tile_band false hh low).union (tile_band true hh (low.trans (i.trans sep))) ?_
  refine Finset.disjoint_left.mpr fun v a b => ?_
  exact (mem_ann.mp a).2.not_ge (sep.trans (mem_ann.mp b).1)

lemma crossAxis_count {a : ℕ} (ha : 0 < a) : (crossAxis a).card = 2*a-1 := by
  rw [crossAxis,Int.card_Ico]
  omega

lemma ann_count (ha : 0 < a) (hb : a ≤ b) :
    (ann a b).card ≤ 8*b*(b-a) := by
  have eq : ann a b = (crossAxis b ×ˢ crossAxis b) \ (crossAxis a ×ˢ crossAxis a) := by
    ext ⟨x,y⟩
    simp only [Finset.mem_sdiff,mem_ann,Finset.mem_product,crossAxis,Finset.mem_Ico,rad]
    omega
  have s : crossAxis a ⊆ crossAxis b := Finset.Ico_subset_Ico (by omega) (by omega)
  rw [eq,Finset.card_sdiff_of_subset (Finset.product_subset_product s s),
    Finset.card_product,Finset.card_product,crossAxis_count ha,crossAxis_count (ha.trans_le hb)]
  rw [tsub_le_iff_right]
  zify [hb,show 1 ≤ 2*a by omega,show 1 ≤ 2*b by omega]
  nlinarith

end Orient.Swap.Str
