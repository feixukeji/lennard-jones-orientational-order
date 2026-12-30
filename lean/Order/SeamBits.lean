import Order.LocalMixed
import Order.LayoutLift
import Order.SeamLog

noncomputable section
open LJ LJ.Local Set Real
open scoped Classical
namespace Orient.Swap.End
open Concrete

private lemma bit_local_root {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
    (c : Context a U j p q ν) (scale : bitRange a j) (b : Period) :
    localRoot b (width a j/4) (bitLog (run a U) j b) := by
  intro X Y _ x agree
  have view : nearView (support b X) (support b Y) x.1 x.1 (width a j/4) := by
    intro t ht
    exact agree.support_iff ⟨0,by rw [shift_zero,add_zero,add_sub_cancel_right]; exact ht⟩
  have same : nearView (support b Y) (support b Y) x.1 x.1 (width a j/4) :=
    fun _ _ => Iff.rfl
  exact (c.view_bit scale (x := x) view).trans (c.view_bit scale (x := x) same).symm

private lemma bit_sum_lift {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
    (c : Context a U j p q ν) (scale : bitRange a j)
    {s : Parts} {b : Period} {z : Plane} (hp : 100*length (run a U) j ≤ b.L)
    (h : Layout s b z a.η (width a j) (length (run a U) j)) {X : Cloud} (sub : X ⊆ s.base) :
    bitSum (run a U) j b X X = bitPlane (run a U) j (up b z X) := by
  have dom (x : Plane × Bits) (hx : x ∈ X) : x.1 ∈ b.domain := by
    apply h.dom
    rw [← s.base_union]
    exact Finset.mem_union_left _ (sub hx)
  have reach : width a j/4 ≤ length (run a U) j := by linarith only [c.bounds.2,c.lp]
  rw [bitSum,bitPlane,up,Finset.sum_image (up_inj (z := z) dom)]
  refine Finset.sum_congr rfl fun x hx => ?_
  have view := layout_view h hp c.lp sub hx
  exact c.view_bit scale (b := b) (X := X) (x := x) (y := liftAt b z x.1)
    (S := ↑((up b z X).image Prod.fst)) (fun t ht => view t (ht.trans reach))

theorem Context.layout_bits {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
    (c : Context a U j p q ν) (scale : bitRange a j)
    {s : Parts} {b : Period} {z : Plane} (hp : 100*length (run a U) j ≤ b.L)
    (h : Layout s b z a.η (width a j) (length (run a U) j)) {Z : Cloud} (sub : Z ⊆ s.F) :
    let r := run a U
    let H := fun X => bitPlane r j (up b z X)
    bitSum r j b s.whole (s.base ∪ Z) =
      H s.ann + (H (s.D ∪ s.I)-H s.I) + (bitSum r j b (s.O ∪ s.F) (s.O ∪ Z)-H s.O) := by
  intro r H
  have hd := c.η.trans_le c.bounds.1
  have lift {X : Cloud} (m : X ⊆ s.base) : bitSum r j b X X = H X :=
    bit_sum_lift c scale hp h m
  have ann : s.ann ⊆ s.base := Finset.subset_union_right
  have inner : s.D ∪ s.I ⊆ s.base := Finset.union_subset Finset.subset_union_left
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans ann))
  rw [← lift ann,← lift inner,← lift (Finset.subset_union_right.trans inner),
    ← lift (Finset.subset_union_right.trans ann)]
  exact layout_roots (bit_local_root c scale b) h hd sub

end Orient.Swap.End
