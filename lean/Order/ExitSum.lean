import Order.ExitIntegral

/-! Successful centres at a fixed scale have disjoint discs on the
period. Across different scales the exit rates are separate summands. -/
noncomputable section
open LJ Real Finset MeasureTheory Filter
open scoped Classical
namespace Orient.Rec
open Concrete

theorem exit_sum : Uniform D fun r _ => ∀ j, r.Spaced j → ∀ p X,
    r.admissible j p X → ∀ N : ℕ → Finset Plane, ∀ Y : Cloud, ∀ S : ℕ → Finset Plane,
    (∀ i < j, S i ⊆ centres p (step r j) N i) →
    (∀ i < j, ∀ x ∈ S i, discSuccess r i p Y x) →
    (∑ i ∈ range j, (S i).card * (8*r.a.c₂*r.a.β)) ≤ exits r j p Y := by
  intro w
  filter_upwards [exit_tuning w] with a tune
  intro _ v cold U _ j sp p X hx N Y S sub success
  let r := run a U
  have hb : 1 < a.B := v.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk : 0 < a.κ := v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cz,le,gain,_⟩ := tune
  refine sum_le_sum fun i hi => ?_
  have hij := mem_range.mp hi
  obtain ⟨pos,room,sep⟩ := disc_room (r := r) hx hb hij.le cz (le _ (sp.1 j le_rfl).1)
  change 0 < discRadius a i at pos
  change 4 * discRadius a i < p.L at room
  have dis (x) (mx : x ∈ S i) (y) (my : y ∈ S i) (ne : x ≠ y) :
      2 * discRadius a i ≤ sepDist p x y :=
    sep.trans ((mem_filter.mp (sub i hij mx)).2 y (mem_filter.mp (sub i hij my)).1 ne).le
  refine le_trans ?_ (exit_integral (U := U) hk cold.1 cz (by linarith only [pos,room]) (R_pos hx hb i)
    Y (S i) dis (success i hij))
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right gain cold.1.le).trans_eq
    (by ring)) (Nat.cast_nonneg _)

end Orient.Rec
