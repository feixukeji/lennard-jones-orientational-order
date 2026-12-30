import Order.Wedge

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Wedge

lemma logarithmic (X : ℕ → ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (row X n - X 0 0)^2 ≤
      (1 + log n) * ∑ w ∈ wedge n, stepCost X w.1 w.2 := by
  let a (j : ℕ) := (√((j:ℝ)+1))⁻¹
  let b (j : ℕ) := √((j:ℝ)+1) * (row X (j+1) - row X j)
  have total : ∑ j ∈ range n, a j * b j = row X n - X 0 0 := by
    have step (j : ℕ) : a j * b j = row X (j+1) - row X j :=
      inv_mul_cancel_left₀ (by positivity : √((j:ℝ)+1) ≠ 0) _
    rw [sum_congr rfl (fun j _ => step j),sum_range_sub (row X) n,
      show row X 0 = X 0 0 by simp [row]]
  have harm : (∑ j ∈ range n, a j ^ 2) ≤ 1 + log n := by
    have sq (j : ℕ) : a j ^ 2 = ((j:ℝ)+1)⁻¹ := by
      unfold a
      rw [inv_pow,Real.sq_sqrt (by positivity)]
    have h := harmonic_le_one_add_log n
    unfold harmonic at h
    push_cast at h
    simpa only [sq] using h
  have energy : (∑ j ∈ range n, b j ^ 2) ≤ ∑ w ∈ wedge n, stepCost X w.1 w.2 := by
    rw [rows]
    refine sum_le_sum fun j _ => ?_
    unfold b
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact row_bound X j
  rw [← total]
  exact (sum_mul_sq_le_sq_mul_sq (range n) a b).trans
    (mul_le_mul harm energy (sum_nonneg fun _ _ => sq_nonneg _)
      (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hn))))

end Orient.Vib.Wedge
