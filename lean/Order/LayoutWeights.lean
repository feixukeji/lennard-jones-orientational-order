import Order.LayoutSmooth
import Order.SeamBits
import Order.RateMixed

noncomputable section
open LJ LJ.Local Real Set
open scoped Classical
namespace Orient.Swap.End
open Concrete

def localLog (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  planeH r.a (r.U j) X + (r.a.β*r.a.μ*X.card - prior r j p (down p X)) +
    hardLog r.a.η none X + bitPlane r j X

theorem Context.layout_weights {a : Params} {U : Correction} {j : ℕ} {p q : Period}
    {ν : Channel} (c : Context a U j p q ν) (hi : (run a U).Input j)
    (cost : Prices a) (br : bitRange a j) (hd : 2*a.η ≤ width a j)
    (scale : ∀ i < j, 4*reach a i ≤ width a j) {s : Parts} {b : Period}
    (use : a.minL j ≤ b.L) (size : 100*length (run a U) j ≤ b.L)
    (h : Layout s b (centre (a.R j) p ν) a.η (width a j) (length (run a U) j))
    {Z : Cloud} (sub : Z ⊆ s.F)
    (rates : ∀ X ⊆ s.base, prior (run a U) j b X =
      prior (run a U) j p (down p (up b (centre (a.R j) p ν) X))) :
    let r := run a U
    let H := fun X => localLog r j p (up b (centre (a.R j) p ν) X)
    |physicalLog r j b s.whole (s.base ∪ Z) - (H s.ann + (H (s.D ∪ s.I)-H s.I) +
      (physicalLog r j b (s.O ∪ s.F) (s.O ∪ Z)-H s.O))| ≤ a.margin j/3 := by
  intro r H
  have ann : s.ann ⊆ s.base := Finset.subset_union_right
  have i : s.I ⊆ s.base := Finset.subset_union_left.trans (Finset.subset_union_left.trans ann)
  have di : s.D ∪ s.I ⊆ s.base := Finset.union_subset Finset.subset_union_left i
  have o : s.O ⊆ s.base := Finset.subset_union_right.trans ann
  have exits := c.layout_rates scale h
  have count := layout_count h
  have hard := layout_hard h size c.η hd
  have bits := c.layout_bits br size h sub
  dsimp only at exits count hard bits
  rw [rates _ ann,rates _ di,rates _ i,rates _ o] at exits
  have chem (X : Cloud) : r.chem j b X = a.β*a.μ*X.card - prior r j b X := rfl
  refine le_trans (le_of_eq (congrArg abs ?_)) (c.layout_smooth cost hi use size h)
  simp only [H,physicalLog,localLog,chem,show r.a = a from rfl]
  rw [count,exits,hard,bits]
  ring

end Orient.Swap.End
