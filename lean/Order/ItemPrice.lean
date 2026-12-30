import Order.ActualList
import Orient.Vib.Mod.Family

noncomputable section
open LJ Real Finset Filter
namespace Orient.Vib.Pinned.Net
open Concrete

theorem item_price (w : Window) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in table w, ∀ U L, Regular a.η L U → PlaneNorm a.η U a.normBudget →
      ∀ l, Margin a (l/2) → ∀ {b : Record} {p : Period} {y : b.Space}
        (G : Net b p y l a.analytic) (phys : Bool) (k : ℕ) (i : G.Sites),
      let V := offsets (listRadius a*2^k)
      Apart (l/2) (G.reference phys i) (insert 0 V) →
      ContDiff ℝ 2 (G.item phys a U k i) ∧ ∀ u v : b.Space,
        ∃ d ∈ insert 0 V, |Mod.D₂ (G.item phys a U k i) u v v| ≤
          ε*(3/32:ℝ)^k*‖G.diff phys v i d‖^2 := by
  apply table_iff.mpr
  refine .of_forall fun _ => ?_
  filter_upwards [self_mem_nhdsWithin] with η pos
  intro L _ Ct _ ct _
  filter_upwards [knobs_large (by decide : 3 < 26) 0,knobs_large (by decide : 10 < 26) 0]
    with g tol n
  obtain ⟨A,ha,H⟩ := item_bound (Mod.radius_pos w).le (show 0 < η from pos) (inv_pos.mpr tol)
  filter_upwards [eventually_ge_atTop (A*(g 10)⁻¹/ε)] with β hb
  intro x _ U L' reg norm l m b p y G phys k i V apart
  have small : A*(g 10)⁻¹/β ≤ ε :=
    (div_le_iff₀ (show 0 < β from m.beta)).mpr ((div_le_iff₀' he).mp hb)
  obtain ⟨sm,h⟩ := H m rfl rfl rfl reg norm (inv_pos.mpr n).le G phys k i apart
  refine ⟨sm,fun u v => ?_⟩
  obtain ⟨d,mem,est⟩ := h u v
  exact ⟨d,mem,est.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right small (by positivity)) (sq_nonneg _))⟩

end Orient.Vib.Pinned.Net
