import Orient.Rec.Fibre.Sparse

noncomputable section
open LJ Set Real
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

theorem Capacity.precise {α : Type} (f : α → ℤ) (E : α → ℝ) {δ : ℝ}
    (pos : 0 < δ) (small : δ ≤ 1)
    (h : ∀ x, δ*|(f x:ℝ)| ≤ 1 + E x) :
    Capacity f fun x => 8 + Real.log (1/δ) + E x := by
  let q (x : α) := ⌊δ * (f x : ℝ)⌋
  let r (x : α) := f x - ⌊(q x : ℝ) / δ⌋
  have residual : Capacity r (fun _ => 3 + log (1/δ)) := by
    apply Capacity.bounded (Finset.Ico (0 : ℤ) ⌈1/δ + 1⌉)
    · intro x
      have lo : (q x : ℝ) / δ ≤ f x := by
        rw [div_le_iff₀ pos, mul_comm]
        exact Int.floor_le _
      have hi : (f x : ℝ) < (q x : ℝ) / δ + 1/δ := by
        rw [← add_div, lt_div_iff₀ pos, mul_comm]
        exact Int.lt_floor_add_one _
      refine Finset.mem_Ico.mpr ⟨sub_nonneg.mpr ?_, Int.lt_ceil.mpr ?_⟩
      · exact_mod_cast (Int.floor_le ((q x : ℝ) / δ)).trans lo
      · unfold r
        rw [Int.cast_sub]
        linarith only [hi, Int.lt_floor_add_one ((q x : ℝ) / δ)]
    · rw [Int.card_Ico, sub_zero, Int.ceil_toNat, exp_add, exp_log (by positivity)]
      have one : 1 ≤ 1/δ := (le_div_iff₀ pos).mpr (by simpa using small)
      refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/δ + 1)).le.trans ?_
      linarith only [one, mul_le_mul_of_nonneg_right (add_one_le_exp 3) (by positivity : 0 ≤ 1/δ)]
  refine ((Capacity.int q).pair residual).weaken (fun x y e => ?_) (fun x => ?_)
  · obtain ⟨eq, er⟩ := Prod.mk.inj e
    unfold r at er
    rw [eq] at er
    exact sub_left_injective er
  · have hx : |δ * (f x : ℝ)| ≤ 1 + E x := by
      rw [abs_mul, abs_of_pos pos]
      exact h x
    have bound : |(q x : ℝ)| ≤ 2 + E x := by
      unfold q
      obtain ⟨lo, hi⟩ := abs_le.mp hx
      exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (δ * (f x : ℝ))],
        by linarith [Int.floor_le (δ * (f x : ℝ))]⟩
    linarith only [bound]

end Orient.Rec.Fibre
