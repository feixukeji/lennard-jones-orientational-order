import Order.ActionOperator
import Order.StrongFlow
import Order.Incoming

/-! The finite-period solution of (8.2), including the time derivative of
each mixed spatial operation. The auxiliary bounds in the construction
depend on the period; Lemma 8.1 is uniform in the period. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo
open Concrete

theorem physical_operator (w : Window) :
    ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
    ∀ j, (run a U).Input j → (run a U).Spaced j → Gates (run a U) j →
    (run a U).Four j → (run a U).Inflow j → ∀ p : Period, a.radius j ≤ p.L →
    let r := run a U
    boundedAction r j p (signedAction r j p) ∧ (∀ V, solves r j V → Centres r j p V) := by
  filter_upwards [Swap.Jet.coefficient_bounds w,Low.fine_event w,Swap.local_scale w]
    with a deriv fine sc
  intro n v c U hu j hi sp g four inflow p hp r
  obtain ⟨one,_,_,far,low⟩ := Swap.period_bounds n sc hp
  have large : 10 + a.η ≤ p.L := by
    have bound := mul_le_mul_of_nonneg_right (Swap.K_large a)
      (Nat.cast_nonneg (a.R j) : 0 ≤ (a.R j:ℝ))
    linarith only [far,one,bound,sc.2.1]
  have hη : 0 < r.a.η := v.2.2.1
  obtain ⟨centres,ints⟩ := action_measure v c hi (Nat.cast_pos.mp (zero_lt_one.trans_le one))
    fine.1 low hp inflow
  refine ⟨Action.operator hη (central a U j p) hi low large (deriv n v c U hu j hi sp g four p hp) ?_,
    fun V sol => centres V sol (fun t ht => ?_)⟩
  · intro t ht f M b
    have borel := sector_borel (j := j) (p := p) (w := f) hη fun k x σ sep col =>
      (b.2 k x σ sep col).1.continuousAt
    exact ints t ht f borel M b.1
  exact sector_borel hη fun k x σ sep col =>
    ((sol.2 p hp).2.1 t ht k x σ sep col).continuousAt

theorem sector_evolution : Uniform D fun r _ =>
    ∀ j, r.Input j → solves r j (r.flow j) ∧
      ∀ p : Period, r.a.radius j ≤ p.L → strongFlow r j p := by
  intro w
  filter_upwards [physical_operator w,minL_le w,Vib.free_uniform w,four_integrals w,lemma81 w]
    with a op low free four incoming
  intro n v c U hu j hi
  let r := run a U
  have inflow := incoming n v c U hu j hi
  have terms := op n v c U hu j hi (free n v c U hu j hi).2 (gates v hu j)
    (four n v c U hu j hi) inflow
  have ex := exists_solution hi (low j) v.2.2.1 fun p hp => (represented (terms p hp).1).1
  have sol := flow_solves ex
  exact ⟨sol,fun p hp => strong_flow v.2.2.1 c hi (low j) (central a U j p) inflow sol hp
    (terms p hp).2 (terms p hp).1⟩

end Orient.Evo
