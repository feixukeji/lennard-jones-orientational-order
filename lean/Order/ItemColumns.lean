import Order.ItemOrigin

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Mod
open Concrete

theorem columns_bound {M : ℕ} (f : Field M →L[ℝ] ℝ) {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ v : Field M, |f v| ≤ A*‖v‖) (u : Plane) (hu : ‖u‖ = 1) :
    ∑ i, (f (atom i u))^2 ≤ A^2 := by
  let w : Field M := ∑ i : Sites M, f (atom i u) • atom i u
  have value : f w = ∑ i, (f (atom i u))^2 := by
    simp only [w, map_sum, map_smul, smul_eq_mul, pow_two]
  have coord (i : Sites M) : w i = f (atom i u) • u := by
    unfold w
    rw [Finset.sum_apply, sum_eq_single_of_mem i (mem_univ _)]
    · simp [atom]
    intro j _ ne
    simp [atom, ne.symm]
  have lower : ‖w‖^2 ≤ f w := by
    refine (field_le w).trans_eq ?_
    rw [value]
    simp only [squares, coord, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
  have upper := (le_abs_self (f w)).trans (h w)
  have small : ‖w‖ ≤ A := by
    by_contra! lt
    have strict := mul_lt_mul_of_pos_right lt (ha.trans_lt lt)
    rw [← pow_two] at strict
    exact strict.not_ge (lower.trans upper)
  rw [← value, pow_two]
  exact upper.trans (mul_le_mul_of_nonneg_left small ha)

end Orient.Vib.Mod
