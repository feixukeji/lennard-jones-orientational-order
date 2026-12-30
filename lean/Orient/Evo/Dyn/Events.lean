import Orient.Evo.Coupling

noncomputable section
open MeasureTheory Set Filter Topology
namespace Orient.Evo
open Concrete

lemma paths_run (a : Params) (U : Correction) (j : ℕ) (p : Period) :
    (run a U).paths j p = paths (run a U) j p := by
  have h (r : Run) (seams : ℕ → Period → Channel → Set Seam)
      (flow : ℕ → ℝ → Correction) :
      paths r j p = paths {r with seams,flow,paths := paths r} j p := by
    rfl
  let r := frame a (trajectory a U)
  exact h r (seams r) (fun i => advance (frame a (history a U i)) i)

lemma reference_large {r : Run} {j : ℕ} {p : Period}
    (c : r.a.Cold) (s : r.Spaced j) (ref : r.reference j p) :
    1 ≤ p.L := by
  rw [ref]
  exact (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) j)).trans
    (c.2.2.2.2.2.2.2.2.2 j _ (s.1 j le_rfl).1)

theorem dynamics_of_events (h : Uniform D fun r _ =>
    ∀ j, r.Input j → r.Spaced j → Gates r j →
      (∀ i < j, Gates r i ∧ r.Four i ∧ r.Ratio i ∧ r.Inflow i ∧ r.Propagated i) →
      ∀ p, r.reference j p → Additive r j p ∧ FinalDensity r j p ∧ ChargeBound r j p) :
    Dynamics D := by
  intro w
  have small : ∀ᶠ a in table w, a.η < 1 := by
    apply table_iff.mpr
    refine .of_forall fun q => ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
      with η hη
    exact fun _ _ _ _ _ _ => .of_forall fun _ => .of_forall fun _ _ _ => hη
  filter_upwards [h w,available w,small] with a f av η
  intro ha v c U hu j input sp g prev p ref
  obtain ⟨add,den,cost⟩ := f ha v c U hu j input sp g prev p ref
  have gates (i) (l : i ≤ j) : Gates (run a U) i := by
    rcases l.eq_or_lt with e|e
    · subst i; exact g
    exact (prev i e).1
  have t := schedule v c av sp ref gates fun _ l => (prev _ l).2.1
  exact coupling t c.2.1 (η.trans_le (reference_large (r := run a U) c sp ref))
    (initial_law t.η t.β hu (t.minL 0 (Nat.zero_le _))) add den cost (paths_run _ _ _ _)

end Orient.Evo
