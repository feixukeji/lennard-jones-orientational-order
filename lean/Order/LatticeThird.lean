import Order.WideTile
import Orient.Evo.Low.Tails

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

theorem lattice_third :
    ∃ K > 0, ∀ S : Finset Lattice, 0 ∉ S → (∑ v ∈ S, (‖pt v‖^3)⁻¹) ≤ K := by
  let F (v : Lattice) := (‖pt v‖^3)⁻¹
  obtain ⟨summable,total⟩ := Local.tsum_nz (G := F) (by simp [F,pt,triPoint_zero])
    Evo.Low.summable3
  have eq : ∑' v, F v = Evo.Low.series3 := total
  refine ⟨1+Evo.Low.series3,add_pos_of_pos_of_nonneg one_pos Evo.Low.small3,fun S _ => ?_⟩
  exact (summable.sum_le_tsum S (fun _ _ => by unfold F; positivity)).trans
    (eq.trans_le (le_add_of_nonneg_left zero_le_one))

end Orient.Vib.Mod
