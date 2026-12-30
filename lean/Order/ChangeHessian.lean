import Order.SmallLists
import Order.CorrectionDiff

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Mod
open Concrete

theorem change_hessian {a : Params} {x L H δ : ℝ} {U W : Correction} {M : ℕ}
    (m : Margin a x) (h : Regular a.η L U) (g : Regular a.η H W)
    (hr : 0 ≤ listRadius a) (hd : 0 ≤ δ) (b : ListBound a (U-W) x δ M) (u v : Field M) :
    |D₂ (fun y => smoothEnergy a U x y-smoothEnergy a W x y) u v v| ≤
      5*(δ*pathCost (listRadius a)*edges v) := by
  have diff : (fun y : Field M => smoothEnergy a U x y - smoothEnergy a W x y) =
      fun y => smoothEnergy a (U-W) x y - pairs a x (M/4:ℝ) y := by
    funext y
    simp only [smooth_split, add_sub_add_left_eq_sub, add_sub_cancel_left, lists, item,
      remainder_sub m h g, sum_sub_distrib]
  have reg := regular_sub h g
  have smooth := (smooth_energy m reg M).of_le (m := 2) (by norm_num)
  rw [diff, hess_sub smooth (pairs_smooth m _)]
  exact lists_hess m reg hr hd b u v

end Orient.Vib.Mod
