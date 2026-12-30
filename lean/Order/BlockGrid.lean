import Orient.Swap.Str.Blocks
import Orient.Vib.Mod.Grid

/-! A square with a lower-left corner at zero and its exact subdivisions.
Coordinates are integer lattice coordinates, independent of any period. -/
noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete

def square (n : ℕ) : Finset Lattice := Ico 0 (n:ℤ) ×ˢ Ico 0 (n:ℤ)
def side (s : ℕ) (x : ℤ) := Ico (x/s*s) (x/s*s+s)
def cell (s : ℕ) (v : Lattice) := side s v.1 ×ˢ side s v.2
def tiles (n s : ℕ) := (square n).image (cell s)

lemma square_card (n : ℕ) : (square n).card = n^2 := by
  simp [square,Int.card_Ico,pow_two]

lemma side_card (s : ℕ) (i : ℤ) : (side s i).card = s := by
  rw [side,Int.card_Ico]; omega

lemma cell_card (s : ℕ) (i : Lattice) : (cell s i).card = s^2 := by
  rw [cell,card_product,side_card,side_card,pow_two]

variable {s n t : ℕ} {i j : ℤ} {v w : Lattice}

lemma side_iff (hs : 0 < s) : j ∈ side s i ↔ j/s = i/s := by
  have p : (0:ℤ) < s := by exact_mod_cast hs
  rw [side,mem_Ico,← Int.le_ediv_iff_mul_le p,
    show i/(s:ℤ)*s+s = (i/s+1)*s by ring,← Int.ediv_lt_iff_lt_mul p]
  omega

lemma cell_iff (hs : 0 < s) :
    w ∈ cell s v ↔ w.1/s = v.1/s ∧ w.2/s = v.2/s := by
  rw [cell,mem_product,side_iff hs,side_iff hs]

lemma own (hs : 0 < s) (v : Lattice) : v ∈ cell s v := (cell_iff hs).mpr ⟨rfl,rfl⟩

lemma cell_eq (hs : 0 < s) (m : w ∈ cell s v) : cell s w = cell s v := by
  obtain ⟨a,b⟩ := (cell_iff hs).mp m
  unfold cell side
  rw [a,b]

lemma cell_nested (hs : 0 < s) (h : s ∣ t) (ht : 0 < t) (v : Lattice) :
    cell s v ⊆ cell t v := by
  obtain ⟨u,rfl⟩ := h
  intro w m
  obtain ⟨a,b⟩ := (cell_iff hs).mp m
  rw [cell_iff ht]
  have aux (x y : ℤ) (eq : x/s = y/s) : x/((s*u:ℕ):ℤ) ≤ y/((s*u:ℕ):ℤ) := by
    have sp : (0:ℤ) < s := by positivity
    have tp : (0:ℤ) < (↑(s*u:ℕ):ℤ) := by exact_mod_cast ht
    have e (z k : ℤ) : k ≤ z/((s*u:ℕ):ℤ) ↔ k*u ≤ z/s := by
      rw [Int.le_ediv_iff_mul_le tp,Int.le_ediv_iff_mul_le sp,Nat.cast_mul,
        mul_comm (s:ℤ),mul_assoc]
    rw [e,← eq,← e]
  exact ⟨le_antisymm (aux _ _ a) (aux _ _ a.symm),le_antisymm (aux _ _ b) (aux _ _ b.symm)⟩

lemma full (hn : 0 < n) (m : v ∈ square n) : cell n v = square n := by
  have h : square n = cell n 0 := by simp [square,cell,side]
  rw [h] at m ⊢
  exact cell_eq hn m

lemma inside (hs : 0 < s) (h : s ∣ n) (m : v ∈ square n) : cell s v ⊆ square n := by
  have hn : 0 < n := by
    by_contra! e
    simp [square,show n = 0 by omega] at m
  exact (cell_nested hs h hn v).trans (full hn m).subset

theorem partition (hs : 0 < s) (h : s ∣ n) : Swap.Str.Partition (square n) s (tiles n s) := by
  have block (i) : Swap.Str.Block (s:ℝ) (side s i) := by
    refine ⟨?_,by rw [side_card],by rw [side_card]; linarith [Nat.cast_nonneg (α := ℝ) s]⟩
    intro i hi j hj k a b
    exact mem_Ico.mpr ⟨(mem_Ico.mp hi).1.trans a,b.trans_lt (mem_Ico.mp hj).2⟩
  refine ⟨?_,?_,?_⟩
  · ext v
    rw [mem_biUnion]
    constructor
    · rintro ⟨D,m,d⟩
      obtain ⟨w,a,rfl⟩ := mem_image.mp m
      exact inside hs h a d
    intro m
    exact ⟨_,mem_image_of_mem _ m,own hs v⟩
  · intro A a B b ne
    obtain ⟨v,_,rfl⟩ := mem_image.mp a
    obtain ⟨w,_,rfl⟩ := mem_image.mp b
    exact disjoint_left.mpr fun i hi hj => ne ((cell_eq hs hi).symm.trans (cell_eq hs hj))
  intro D m
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  exact ⟨_,_,rfl,block _,block _⟩

def proj (s : ℕ) (P : Patch) : Patch := fun i => Concrete.mean (cell s i) P

lemma one (P : Patch) : proj 1 P = P := by
  funext v
  have e : cell 1 v = {v} := by
    ext w
    simp [cell_iff (by decide : 0 < 1),Prod.ext_iff]
  simp [proj,e,Concrete.mean]

lemma on_cell (hs : 0 < s) (P : Patch) (m : w ∈ cell s v) :
    proj s P w = proj s P v := by rw [proj,proj,cell_eq hs m]

end Orient.Vib.Block
