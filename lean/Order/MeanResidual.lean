import Order.Residual

noncomputable section
open LJ Set Real
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

theorem Capacity.quantized {α : Type} {u γ : ℝ} (hu : 0 < u)
    (hg : 0 < γ) (hs : γ ≤ 1) (F : α → Plane × Plane) (G : Plane × Plane)
    (E : α → ℝ) (bound : ∀ x, u*‖F x-G‖ ≤ E x) :
    Capacity (fun x => bin (γ/u) (F x)) fun x => 4*(8+Real.log (1/γ)+E x) := by
  have gap (a b : ℝ) : |(⌊a⌋ : ℝ) - ⌊b⌋| ≤ 1 + |a - b| := by
    rw [abs_le]
    constructor
    · linarith only [Int.lt_floor_add_one a, Int.floor_le b, neg_le_abs (a - b)]
    · linarith only [Int.floor_le a, Int.lt_floor_add_one b, le_abs_self (a - b)]
  let cost (x : α) := 8 + Real.log (1/γ) + E x
  have plane (P : α → Plane) (Q : Plane) (le : ∀ x, ‖P x - Q‖ ≤ ‖F x - G‖) :
      Capacity (fun x => Code.round (γ/u) (P x) - Code.round (γ/u) Q)
        (fun x => cost x + cost x) := by
    have coord (i : Fin 2) :
        Capacity (fun x => ⌊P x i / (γ/u)⌋ - ⌊Q i / (γ/u)⌋) cost := by
      apply Capacity.precise _ E hg hs
      intro x
      have hi := (PiLp.norm_apply_le (P x - Q) i).trans (le x)
      rw [PiLp.sub_apply, Real.norm_eq_abs] at hi
      rw [Int.cast_sub]
      refine (mul_le_mul_of_nonneg_left (gap _ _) hg.le).trans ?_
      rw [← sub_div, abs_div, abs_of_pos (div_pos hg hu), div_div_eq_mul_div,
        mul_add, mul_one, mul_div_cancel₀ _ hg.ne', mul_comm _ u]
      exact add_le_add hs ((mul_le_mul_of_nonneg_left hi hu.le).trans (bound x))
    exact (coord 0).pair (coord 1)
  have left := plane (fun x => (F x).1) G.1 (fun x => by
    rw [Prod.norm_def, Prod.fst_sub]
    exact le_max_left _ _)
  have right := plane (fun x => (F x).2) G.2 (fun x => by
    rw [Prod.norm_def, Prod.snd_sub]
    exact le_max_right _ _)
  refine (left.pair right).weaken (fun x y e => ?_) (fun x => ?_)
  · exact sub_left_injective (b := bin (γ/u) G) e
  · unfold cost
    exact le_of_eq (by ring)

end Orient.Rec.Fibre
