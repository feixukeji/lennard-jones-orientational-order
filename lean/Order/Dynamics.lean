import Order.PushBalance
import Order.PushStage
import Order.Stability

/-! The forward identity against bounded measurable tests gives the
terminal law and the expected number of changes, for the same process. -/
noncomputable section
open MeasureTheory Set Filter LJ
open scoped ENNReal
namespace Orient
open Concrete Evo Dyn

theorem weak_equations : Uniform D fun r _ =>
    ∀ j, r.Input j → r.Spaced j → Gates r j →
      (∀ i < j, Gates r i ∧ r.Four i ∧ r.Ratio i ∧ r.Inflow i ∧ r.Propagated i) →
      ∀ p, r.reference j p → WeakEquations r j p := by
  intro w
  filter_upwards [stage_uniform w,Swap.protected_uniform w,Vib.free_uniform w]
    with a stages collar free
  intro ha v c U hu j input sp g prev p ref
  obtain ⟨bits,all⟩ := stages ha v c U hu j input sp g prev p ref
  apply weak_of_push bits
  intro i hi
  have s := all i hi
  have pre : (run a U).Input i :=
    ⟨fun k hk => input.1 k (hk.trans hi.le),fun k hk => input.2 k (hk.trans hi)⟩
  have sp' := (free ha v c U hu i pre).2
  have num : Numeric a := ha
  have pos : 0 < a.R i := Nat.cast_pos.mp
    (show 0 < (a.R i:ℝ) by nlinarith [num.span i,Nat.cast_nonneg (α := ℝ) i])
  exact ⟨s,Dyn.push s pos (prev i hi).2.2.2.1 (collar ha v c U hu i sp' p
    (s.s.minL (i+1) le_rfl))⟩

theorem dynamics : Dynamics D := dynamics_of_weak weak_equations

end Orient
