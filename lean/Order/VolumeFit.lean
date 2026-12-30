import Order.VolumeFitPolar
import Order.VolumeFitRegions

noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Evo.Volume
open Concrete

theorem fit_image {a : Params} {j : ℕ} {p q : Period} {ν μ : Channel}
    {e : Plane ≃ᵢ Plane} {b : Bool} (h : handed e b) (hR : 1000 ≤ a.R j)
    {l : ℝ} (hl : 0 < l) (m : fitMatch a j p q ν μ e b) :
    let R := a.R j
    centre R q μ = e (centre R p ν) ∧
    Swap.Jet.OldTest.fitCap l (matrix R q μ) = Swap.Jet.OldTest.fitCap l (matrix R p ν) ∧
    (Swap.Jet.OldTest.fitCap l (matrix R p ν) ≠ 0 →
      ∀ i, motion R l q μ (axis b i) = e (motion R l p ν i)) := by
  intro R
  have centre' := Fit.centre_eq hR m
  have best := le_antisymm (Fit.minimum_le h hR hl m)
    (Fit.minimum_le (Fit.inverse_handed h) hR hl (Fit.inverse_match m))
  have cap' : Swap.Jet.OldTest.fitCap l (matrix R q μ) =
      Swap.Jet.OldTest.fitCap l (matrix R p ν) := congrArg (cap (l/100)) best
  refine ⟨centre',cap',fun on' i => ?_⟩
  obtain ⟨φ,cost,rot⟩ := Fit.cost_image h hR m l (angle R p ν)
  have nonzero := cap'.trans_ne on'
  have unique := Fit.unique_rotation hl nonzero (best.trans cost.symm)
  have image : rotP (angle R q μ) (triPoint l (axis b i)) =
      e.toRealLinearIsometryEquiv (rotP (angle R p ν) (triPoint l i)) :=
    (unique _).trans (rot i)
  have translate (x y : Plane) : e x + e.toRealLinearIsometryEquiv y = e (x+y) := by
    rw [Fit.affine e (x+y),map_add,Fit.affine e x]
    abel
  rw [motion,motion,centre',image,translate]

theorem regularity_image (w : Window) :
    ∀ᶠ a in table w, Numeric a → a.Valid → ∀ U j, (run a U).Spaced j →
    ∀ (e : Plane ≃ᵢ Plane) (b : Bool) (X Y T W : Patch),
      (∀ i ∈ extend (patch (a.R j) true), Y (axis b i) = e (X i)) →
      (∀ i, W (axis b i) = e (T i)) →
      regularity a j Y W = regularity a j X T := by
  filter_upwards [Swap.Jet.OldTest.scales w] with a scale
  intro n v U j sp e b X Y T W hy hw
  have s := scale n v U j sp
  have h : Fit.Tracks (a.R j) b e.toRealLinearIsometryEquiv (X-T) (Y-W) := by
    intro i hi
    rw [Pi.sub_apply,Pi.sub_apply,hy i hi,hw,Fit.diff]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (Fit.displacement h _) (Fit.edges h _)) (Fit.margin_product s hy))
    (Finset.prod_congr rfl fun _ hk => Fit.rectangle_product s h hk _)

end Orient.Evo.Volume
