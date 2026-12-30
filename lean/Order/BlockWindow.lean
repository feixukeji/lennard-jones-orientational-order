import Order.BlockGrid
import Orient.Vib.Mod.Chart

noncomputable section
open LJ LJ.Local Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete FinVol

def blockField {M : ℕ} (i : Sites M) (u : Field M) := periodic u i

theorem field_bounds {n M : ℕ} (hm : 0 < M) (hn : n ≤ M) (i : Sites M) (u : Field M) :
    Swap.Str.mass₂ (square n) (blockField i u) ≤ squares u ∧
      Swap.Str.gradient (square n) (blockField i u) ≤ 6*Mod.edges u := by
  let r (v : Lattice) := translation hm v i
  have inj : Set.InjOn r ↑(square n) := by
    intro v hv w hw eq
    simp only [mem_coe, square, mem_product, mem_Ico] at hv hw
    exact Mod.local_inj hm i (by omega) (by omega) (by omega) (by omega) eq
  constructor
  · change (∑ v ∈ square n, ‖periodic u i v‖^2) ≤ ∑ j, ‖u j‖^2
    simp only [reindex hm]
    rw [← sum_image inj (f := fun j => ‖u j‖^2)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  · unfold Swap.Str.gradient Swap.Str.edges blockField
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans ?_
    rw [sum_product, sum_comm]
    refine le_trans (b := ∑ _j : Fin 6, Mod.edges u) (sum_le_sum fun j _ => ?_) (by simp)
    refine le_trans (le_of_eq ?_) (Mod.spoke_sum hm u j _ r inj)
    refine sum_congr rfl fun v _ => ?_
    rw [periodic_comp, reindex hm u i v]
    rfl

end Orient.Vib.Block
