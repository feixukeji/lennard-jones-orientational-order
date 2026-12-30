import Order.JetLabels
import Order.Stability
import Order.PrelimJetsTotal

noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

theorem prelim_jets (w : Window) (d : ℕ) :
    ∃ e : ℕ, ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U j,
    (run a U).Spaced j → ∀ p : Period, a.radius j ≤ p.L →
    (∀ i ≤ j, weightJets a U i d p) → preliminaryJets a U j e p := by
  refine ⟨6 + Prelim.degree d,?_⟩
  filter_upwards [refill_scale w,wider_scale w,broad_scale w,
    large_radius w (Prelim.loss_estimate d)] with a rs sc wide loss_le
  intro n v _ U j sp p _ weights i ij z Y sep dom
  have sector := Prelim.kept_sector a U i sep dom
  have b := Prelim.at_level rs n v sc wide (spacing_range v sp ij) (weights i ij)
    sector (loss_le n i) z Y
  have le : a.R i ≤ a.R j :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := n.base; omega) ij)
  refine ((b.weaken (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr le) _)).congr ?_).here
  exact .of_forall fun u =>
    congrArg (total a (run a U).spacing i p z) (kept_moves (a.topBit i) Y p u).symm

end Orient.Swap.Jet
