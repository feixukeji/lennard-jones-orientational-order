import Orient.Evo.Dyn.Weak
import Orient.Evo.Dyn.Current
import Orient.Evo.Dyn.LawMeas
import Orient.Evo.Low.Trigger

noncomputable section
open MeasureTheory Set Filter LJ LJ.Local
namespace Orient.Evo
open Concrete Dyn

lemma Schedule.earlier {r : Run} {i j : ℕ} {p : Period} (s : Schedule r j p)
    (hi : i ≤ j) : Schedule r i p := by
  induction hi with
  | refl => exact s
  | step _ ih => exact ih s.restrict

structure WeakEquations (r : Run) (j : ℕ) (p : Period) : Prop where
  mass : ∀ i < j, Conserved r i p
  exchange : ∀ i < j, Exchange r i p
  finalLaw : ∀ B : Set (Config × Bool), MeasurableSet B → Trace r p j (terminalTest r j p B)
  charges : ∀ i < j, WeakCharge r i p ∧ Trace r p i (extra r i p)

theorem dynamics_of_weak (h : Uniform D fun r _ =>
    ∀ j, r.Input j → r.Spaced j → Gates r j →
      (∀ i < j, Gates r i ∧ r.Four i ∧ r.Ratio i ∧ r.Inflow i ∧ r.Propagated i) →
      ∀ p, r.reference j p → WeakEquations r j p) : Dynamics D := by
  apply dynamics_of_balance
  intro w
  filter_upwards [h w,change_size w,available w,Low.fine_event w] with a f sz av fine
  intro ha v c U hu j input sp g prev p ref
  let r := run a U
  have q := f ha v c U hu j input sp g prev p ref
  have gates (i) (l : i ≤ j) : Gates r i := by
    rcases l.eq_or_lt with e|e
    · subst i; exact g
    exact (prev i e).1
  have all := schedule v c av sp ref gates fun _ l => (prev _ l).2.1
  have s (i) (hi : i ≤ j) : Schedule r i p := all.earlier hi
  have pre (i) (hi : i ≤ j) : r.Input i :=
    ⟨fun k hk => input.1 k (hk.trans hi),fun k hk => input.2 k (lt_of_lt_of_le hk hi)⟩
  have m (i) (hi : i ≤ j) := Dyn.meas_events (U := U) v ha fine.1 (pre i hi) p
  have steps : Steps r j p := by
    intro i hi
    have pr := (prev i hi).2.2.2.2
    exact ⟨pr,trim_output a U i p,Dyn.normalize c v (s (i+1) hi) (pre i hi.le) pr (q.mass i hi)⟩
  refine ⟨m _ le_rfl,density all hu steps q.finalLaw,fun i hi => ?_⟩
  exact balance (s _ hi) hu (fun k hk => steps k (lt_of_lt_of_le hk hi))
    (m i hi.le) (m _ hi) (sz ha v c U hu) (q.exchange i hi)
    (q.charges i hi).1 (q.charges i hi).2

end Orient.Evo
