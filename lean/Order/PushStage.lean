import Orient.Evo.Dyn.Push
import Orient.Evo.Dynamics

noncomputable section
open MeasureTheory Set Filter LJ LJ.Local
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

theorem stage_uniform : Uniform D fun r _ =>
    ∀ j, r.Input j → r.Spaced j → Gates r j →
      (∀ i < j, Gates r i ∧ r.Four i ∧ r.Ratio i ∧ r.Inflow i ∧ r.Propagated i) →
      ∀ p, r.reference j p → BitMeas r p ∧ ∀ i < j, Stage r i p := by
  intro w
  filter_upwards [stage_rate w,change_size w,available w,Low.fine_event w]
    with a rateBound size av fine
  intro ha v c U hu j input sp g prev p ref
  let r := run a U
  have gates (i) (hi : i ≤ j) : Gates r i := by
    rcases hi.eq_or_lt with e | lt
    · subst i; exact g
    exact (prev i lt).1
  have all := schedule v c av sp ref gates fun i hi => (prev i hi).2.1
  have bits := bit_meas v fine.1 U p
  refine ⟨bits,fun i hi => ?_⟩
  have s : Schedule r (i+1) p := all.earlier hi
  have pre : r.Input i :=
    ⟨fun k hk => input.1 k (hk.trans hi.le),fun k hk => input.2 k (hk.trans hi)⟩
  obtain ⟨gi,_,_,inf,prop⟩ := prev i hi
  have fin := Z_finite s.η s.β pre (s.minL i (Nat.le_succ i)) gi
    fun k _ => exit_nonneg c v U k p
  have rate := (rateBound ha v c U hu i inf prop p (s.minL (i+1) le_rfl)).1
  have num : Numeric a := ha
  have hr : 0 < a.R i := Nat.cast_pos.mp (show 0 < (a.R i:ℝ) by
    nlinarith [num.span i,Nat.cast_nonneg (α := ℝ) i])
  exact ⟨s,c,prop,fin,fun X => ⟨exit_nonneg c v U i p X,exit_le v c U i p X⟩,
    rate,weight_measurable s pre bits,fun _ _ _ m => exit_meas a U i p m,
    kernel_measurable v fine.1 (pre.1 i le_rfl).1 hr p,bits,size ha v c U hu⟩

theorem weak_of_push {r : Run} {j : ℕ} {p : Period} (b : BitMeas r p)
    (h : ∀ i < j, Stage r i p ∧ Push r i p) : WeakEquations r j p := by
  have gen (i) (hi : i < j) := (h i hi).1.generator (h i hi).2
  refine ⟨fun i hi => (h i hi).1.conserved (gen i hi),fun i hi => (h i hi).2.exchange,
    fun _ hb => trace_of_push b h (nice_terminal hb),fun i hi => ?_⟩
  exact ⟨(h i hi).1.weak_charge (gen i hi),
    trace_of_push b (fun k hk => h k (hk.trans hi)) (h i hi).1.extra_nice⟩

end Orient.Evo.Dyn
