import Orient.Swap.Str.Levels
import Orient.Swap.Annulus

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete Swap.Str

theorem strip_members {a : Params} {n k : ℕ} (hk : 1 ≤ k) (hh : 0 < mesh a n k)
    {D : Finset Lattice} (m : D ∈ rectangles a n k) :
    D ⊆ patch n true ∧
      ∃ I J : Finset ℤ, Block (mesh a n k) I ∧ Block (mesh a n k) J ∧ D = I ×ˢ J := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  change 0 < mesh a n (j+1) at hh
  simp only [rectangles,List.mem_flatMap] at m
  obtain ⟨side,_,short,_,I,hi,J,hj,neg,_,m⟩ := m
  let d := strip n (j+1) side
  let r := if short then (d.1:ℤ) else (d.2:ℤ)
  have limits : 2*n ≤ d.1 ∧ d.2 ≤ 5*n := by
    obtain ⟨lo,inner,outer,up,_⟩ := Swap.Str.bounds n j
    cases side <;> unfold d <;> omega
  have width_eq : d.2 = d.1 + width n (j+1) := rfl
  have hw := mesh_le a n (j+1)
  have wn : width n (j+1) ≤ n := Nat.div_le_self _ _
  have room : (mesh a n (j+1):ℤ) ≤ r-(1-r) ∧ r ≤ (d.2:ℤ) := by
    unfold r
    split <;> omega
  have rows := division (l := 1-r) (r := r) hh room.1
  have cols := reflected (division (l := d.1) (r := d.2) hh (by omega)) neg
  let H := reflect neg J
  have hH : H ∈ (pieces (mesh a n (j+1)) d.1 d.2).map (reflect neg) := List.mem_map_of_mem hj
  have shape : D = I ×ˢ H ∨ D = H ×ˢ I := by
    let T := if short then H ×ˢ I else I ×ˢ H
    change D ∈ [T,T.image Prod.swap] at m
    rw [List.mem_cons,List.mem_singleton] at m
    unfold T at m
    split at m <;> rw [image_swap_product] at m
    · exact m.symm
    · exact m
  have inside (x) (hx : x ∈ I) (y) (hy : y ∈ H) :
      (x,y) ∈ patch n true ∧ (y,x) ∈ patch n true := by
    have bx := mem_Ico.mp (rows.sub I hi hx)
    have by' := cols.sub H hH hy
    have yr : 2*n ≤ y.natAbs ∧ y.natAbs ≤ 5*n := by
      cases neg <;> simp [reflect,neg_eq_iff_eq_neg] at by' <;> omega
    constructor <;> apply Swap.in_patch <;> simp only [rad] <;> omega
  rcases shape with rfl|rfl
  · refine ⟨?_,I,H,rows.valid I hi,cols.valid H hH,rfl⟩
    rintro ⟨x,y⟩ h
    exact (inside x (mem_product.mp h).1 y (mem_product.mp h).2).1
  · refine ⟨?_,H,I,cols.valid H hH,rows.valid I hi,rfl⟩
    rintro ⟨y,x⟩ h
    exact (inside x (mem_product.mp h).2 y (mem_product.mp h).1).2

end Orient.Rec
