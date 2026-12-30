import Order.TestWindows
import Order.SquareDomain

noncomputable section
open LJ LJ.Local Finset
open scoped Classical
namespace Orient.Rec
open Concrete

private lemma window_radius {n : ℕ} (hn : 1024 ≤ n) {v : Lattice}
    (hv : v ∈ extend (patch n true)) : 2*n ≤ 3*rad v ∧ 2*rad v ≤ 13*n := by
  have base {u : Lattice} (hu : u ∈ patch n true) : 3*n ≤ 4*rad u ∧ 4*rad u ≤ 25*n :=
    (mem_filter.mp hu).2
  rcases mem_union.mp hv with h|h
  · have := base h
    omega
  obtain ⟨⟨u,j⟩,hu,rfl⟩ := mem_image.mp h
  have bounds := base (u := u) (mem_product.mp hu).1
  have step := Swap.spoke_rad u j
  dsimp only
  omega

private lemma window_span {d : ℕ} {I : Finset ℤ} (b : Swap.Str.Block d I)
    {x y : ℤ} (hx : x ∈ I) (hy : y ∈ I) : (x-y).natAbs ≤ 2*d := by
  have upper : I.card ≤ 2*d := by exact_mod_cast b.upper
  have bound (i j : ℤ) (hi : i ∈ I) (hj : j ∈ I) : j-i ≤ (2*d : ℕ) := by
    have sub : Icc i j ⊆ I := fun k hk =>
      b.connected i hi j hj k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
    have c := (card_le_card sub).trans upper
    rw [Int.card_Icc] at c
    omega
  have lo := bound x y hx hy
  have hi := bound y x hy hx
  omega

theorem window_shape {a : Params} {i : ℕ} (hr : 1024 ≤ a.R i)
    (mp : ∀ k ∈ Icc 1 (12*Nat.clog 2 (a.R i)), 0 < mesh a (a.R i) k)
    {m : Observation} (h : m ∈ windows a i) :
    let n := a.R i
    ∃ v : Lattice, 2*n ≤ 3*rad v ∧ 2*rad v ≤ 13*n ∧
      ∃ s : ℕ, 0 < s ∧ s ≤ n/8 ∧ m.2 ≤ 16*s ∧ s^2 ≤ 4*m.1.card ∧
        m.1 ⊆ gridBox v s := by
  have center {v : Lattice} (hv : v ∈ m.1) : 2*a.R i ≤ 3*rad v ∧ 2*rad v ≤ 13*a.R i :=
    window_radius hr ((window_range (by omega) mp h).2.2 hv)
  dsimp only
  rcases mem_union.mp h with h|h
  · rcases mem_union.mp h with h|h
    · obtain ⟨v,_,rfl⟩ := mem_image.mp h
      obtain ⟨lo,hi⟩ := center (mem_singleton_self v)
      refine ⟨v,lo,hi,1,one_pos,by omega,by norm_num,by norm_num,singleton_subset_iff.mpr ?_⟩
      simp [grid_mem,rad]
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    have eq : fitBox (a.R i) v = gridBox (fitSite (a.R i) v) (a.R i/16) := by
      rw [fitBox,← grid_image]
      simp only [add_comm (fitSite (a.R i) v)]
    simp only [eq] at center ⊢
    obtain ⟨lo,hi⟩ := center (v := fitSite (a.R i) v) (by simp [grid_mem,rad])
    -- Round the enclosing radius up so that 16*s covers the full reading scale.
    refine ⟨_,lo,hi,(a.R i+15)/16,by omega,by omega,by omega,?_,?_⟩
    · rw [grid_card]
      exact (Nat.pow_le_pow_left (show (a.R i+15)/16 ≤ 2*(a.R i/16)+1 by omega) 2).trans
        (by omega)
    intro u hu
    exact grid_mem.mpr ((grid_mem.mp hu).trans (by omega))
  obtain ⟨k,hk,h⟩ := mem_biUnion.mp h
  obtain ⟨D,hD,rfl⟩ := mem_image.mp h
  have hp := mp k hk
  obtain ⟨_,I,J,bI,bJ,rfl⟩ := strip_members (mem_Icc.mp hk).1 hp (List.mem_toFinset.mp hD)
  have hI : mesh a (a.R i) k ≤ I.card := by exact_mod_cast bI.lower
  have hJ : mesh a (a.R i) k ≤ J.card := by exact_mod_cast bJ.lower
  obtain ⟨x,hx⟩ := card_pos.mp (hp.trans_le hI)
  obtain ⟨y,hy⟩ := card_pos.mp (hp.trans_le hJ)
  obtain ⟨lo,hi⟩ := center (v := (x,y)) (mem_product.mpr ⟨hx,hy⟩)
  have small : mesh a (a.R i) k ≤ a.R i/16 := by
    refine (Swap.Str.mesh_le a (a.R i) k).trans (Nat.div_le_div_left ?_ (by norm_num))
    have : 0 < (1+k)^2 := by positivity
    omega
  refine ⟨(x,y),lo,hi,2*mesh a (a.R i) k,by omega,by omega,by dsimp; omega,?_,?_⟩
  · dsimp only
    rw [card_product,mul_pow,pow_two (mesh a (a.R i) k)]
    exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul hI hJ)
  intro u hu
  obtain ⟨huI,huJ⟩ := mem_product.mp hu
  exact grid_mem.mpr (max_le (window_span bI huI hx) (window_span bJ huJ hy))

end Orient.Rec
