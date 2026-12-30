import Order.WideTile

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete
open Block (patchSize)

variable {b : Record} {p : Period} {y : b.Space} {l q A : ℝ} (G : Net b p y l q)
    {s : G.Sites} {k : ℕ}

lemma tile_inj (op : G.openAt (G.originAt k s) (wideSide k)) :
    Set.InjOn (fun w => move G.frame w s) ↑(Block.square (16^k)) := by
  have zero : hex (0 : Lattice) ≤ 4*16^k := Nat.zero_le _
  have fit : 2*patchSize (wideSide k) ≤ wideSide k := by rw [wide_scale, wide_side]; omega
  intro w hw u hu eq
  have same := (G.wide_step op hw zero).symm.trans
    ((congrArg (move G.frame 0) eq).trans (G.wide_step op hu zero))
  have coords := op.1.2 (square_in_ball fit (wide_mem hw zero))
    (square_in_ball fit (wide_mem hu zero)) (congrArg Prod.fst same)
  exact add_left_cancel (add_right_cancel coords)

lemma tile_sum_eq (op : G.openAt (G.originAt k s) (wideSide k)) (X : G.Sites → ℝ) :
    (∑ w ∈ Block.square (16^k), X (move G.frame w s)) =
      ∑ e ∈ G.tileSet k s, X e := by
  rw [tileSet, sum_image (G.tile_inj op)]

lemma tile_reaches (op : G.openAt (G.originAt k s) (wideSide k))
    {e : G.Sites} (he : e ∈ G.tileSet k s) {v : Lattice} (hv : hex v ≤ 4*16^k) :
    ∃ u ∈ Block.square (patchSize (wideSide k)),
      move G.frame v e = move G.frame u (G.originAt k s) := by
  obtain ⟨w, hw, rfl⟩ := mem_image.mp he
  exact ⟨inset k+w+v, wide_mem hw hv, G.wide_step op hw hv⟩

end Orient.Vib.Pinned.Net
