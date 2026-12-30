import Order.Ray

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Pinned

lemma line_mass (f : ℕ → ℝ) {H : ℕ} (hh : 0 < H) :
    (H:ℝ)*(f 0)^2 ≤ 2*(∑ k ∈ range H, (f k)^2) +
      2*(H:ℝ)^2 * (∑ k ∈ range H, (f (k+1)-f k)^2) := by
  let E := ∑ j ∈ range H, (f (j+1)-f j)^2
  have each (k) (hk : k ∈ range H) : (f 0)^2 ≤ 2*(f k)^2 + 2*((H:ℝ)*E) := by
    have le := (mem_range.mp hk).le
    have travel : (f k - f 0)^2 ≤ (H:ℝ)*E := by
      rw [← sum_range_sub f k]
      refine sq_sum_le_card_mul_sum_sq.trans ?_
      rw [card_range]
      exact mul_le_mul (Nat.cast_le.mpr le)
        (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr le) (fun _ _ _ => sq_nonneg _))
        (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_pos.mpr hh).le
    linarith only [travel, sq_nonneg (2*f k - f 0)]
  have total := sum_le_sum each
  rw [sum_add_distrib, ← mul_sum] at total
  simp only [sum_const, card_range, nsmul_eq_mul] at total
  exact total.trans_eq (by unfold E; ring)

end Orient.Vib.Pinned
