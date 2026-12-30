import Order.SmallLists
import Orient.Vib.History
import Orient.Evo.Lower

noncomputable section
open LJ Filter
namespace Orient.Evo.Low
open Concrete

theorem ideal_energy : Uniform D fun r _ => ∀ j, r.Input j → ∀ u : Field (r.a.M j),
    0 ≤ smoothEnergy r.a (r.zeroBit j) (r.spacing j) u := by
  intro w
  obtain ⟨_,_,_,_,forms⟩ := Vib.Mod.complete_forms w
  filter_upwards [forms,Vib.FinVol.domains w] with a form dom
  intro num valid cold U _ j input u
  have hm : 4 ≤ a.M j := by
    change Numeric a at num
    have hb : 0 < a.B := lt_of_lt_of_le (by norm_num : 0 < (4:ℕ)) num.base
    have hr : 0 < a.R j := Nat.mul_pos (Nat.ceil_pos.mpr (pow_pos cold.1 2)) (pow_pos hb j)
    unfold Params.M
    omega
  have ref := Vib.zero_input (r := D.run a U) valid input j le_rfl
  obtain ⟨L,_,reg,_⟩ := ref.1
  have mem := dom.extend (Vib.ref_mem a U valid j)
  have law := form _ L reg (Vib.reference_norm ref) _ mem _ hm
  exact law.forms.nonneg law.margin reg u

end Orient.Evo.Low
