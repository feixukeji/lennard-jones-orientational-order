import Order.SeamMasks

noncomputable section
open LJ LJ.Local Set Real
open scoped Classical
namespace Orient.Swap.End
open Concrete

theorem Context.layout_smooth {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
    (c : Context a U j p q ν) (cost : Prices a) (hi : (run a U).Input j)
    {s : Parts} {b : Period} (use : a.minL j ≤ b.L) (size : 100*length (run a U) j ≤ b.L)
    (layout : Layout s b (centre (a.R j) p ν) a.η (width a j) (length (run a U) j)) :
    let r := run a U
    let plane := fun X => planeH a (r.U j) (up b (centre (a.R j) p ν) X)
    |r.smooth j b s.whole - (plane s.ann + (plane (s.D ∪ s.I) - plane s.I) +
      (r.smooth j b (s.O ∪ s.F) - plane s.O))| ≤ a.margin j/3 := by
  intro r plane
  let z := centre (a.R j) p ν
  let X := s.D ∪ (s.I ∪ s.M)
  have sub : X ⊆ s.base :=
    Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_left
  have whole : X ⊆ s.whole := by
    rw [← s.base_union]
    exact sub.trans Finset.subset_union_left
  have sep : separated b a.η X := fun _ hx _ hy => layout.sep _ (whole hx) _ (whole hy)
  have dom : ∀ x ∈ X, x.1 ∈ b.domain := fun _ hx => layout.dom _ (whole hx)
  have lifted : up b z X ⊆ up b z s.base := Finset.image_mono _ sub
  have near (x) (hx : x ∈ up b z X) : ‖x.1-z‖ ≤ 9*length (run a U) j :=
    layout.small _ (lifted hx)
  obtain ⟨dd,di,dm,df⟩ := layout.apart
  have dis : Disjoint s.D (s.I ∪ s.M) :=
    dd.mono_right (Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_left)
  have count : (up b z X).card = s.D.card + (s.I ∪ s.M).card :=
    (Finset.card_image_of_injOn (up_inj (z := z) dom)).trans (Finset.card_union_of_disjoint dis)
  have price := c.split_cost cost (X := up b z X) (up_sep sep z) near
  rw [count,Nat.cast_add] at price
  have hb := (budget_le (a := a) c.valid.2.2.2.2.2.2.2.2.2.2.1 j).1
  refine (split_energy (a := a) (U := (run a U).U j) (p := b) (z := z)
    (L := a.minL j) (b := a.budget j) (r := 11*length (run a U) j) (d := width a j)
    (D := s.D) (I := s.I) (M := s.M) (O := s.O) (F := s.F)
    (hi.1 j le_rfl) hb use c.cold.1 (by linarith only [size,c.lp]) c.η c.bounds.1
    (by linarith only [size,c.lp,c.bounds.1,c.bounds.2]) layout.sep layout.dom
    dd di dm df ?_ ?_ layout.farD layout.farF).trans price
  · intro x hx
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (layout.small x hx).trans (by linarith only [c.lp])
  · intro x hx
    exact (near x hx).trans (by linarith only [c.lp,c.bounds.2])

end Orient.Swap.End
