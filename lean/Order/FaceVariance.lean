import Order.Triangle

noncomputable section
open LJ Real Finset
open scoped Classical RealInnerProductSpace
namespace Orient.Faces

theorem face_variance {S : Finset Plane} (small : S.card ≤ 6)
    {l : ℝ} (hl : 0 < l) (a : Plane → ℝ) (mass : ∑ x ∈ S, a x = 0)
    (centre : ∑ x ∈ S, a x • x = 0)
    (low : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 99/100*l^2 ≤ ‖x-y‖^2)
    (high : ∀ x ∈ S, ∀ y ∈ S, 0 < a x*a y → ‖x-y‖^2 ≤ 101/100*l^2) :
    ∀ x ∈ S, a x = 0 := by
  have cancel : (∑ x ∈ S, ∑ y ∈ S, a x*a y*‖x-y‖^2) = 0 := by
    have row (x : Plane) : (∑ y ∈ S, a y*‖x-y‖^2) = ∑ y ∈ S, a y*‖y‖^2 := by
      calc
        _ = ∑ y ∈ S, (a y*‖x‖^2 - 2*⟪x, a y • y⟫ + a y*‖y‖^2) := by
          refine sum_congr rfl fun y _ => ?_
          rw [norm_sub_sq_real, real_inner_smul_right]
          ring
        _ = _ := by
          rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ← inner_sum,
            mass, centre, inner_zero_right, zero_mul, mul_zero, sub_zero, zero_add]
    simp_rw [mul_assoc, ← mul_sum, row]
    rw [← sum_mul, mass, zero_mul]
  have each (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      a x*a y*‖x-y‖^2 ≤ l^2 * (a x*a y + ((a x)^2+(a y)^2)/200 -
        (if y = x then (a x)^2 else 0)) := by
    by_cases eq : y = x
    · subst y
      rw [sub_self, norm_zero, ite_eq_left rfl]
      linarith only [mul_nonneg (sq_nonneg l) (sq_nonneg (a x))]
    rw [ite_eq_right eq, sub_zero]
    rcases lt_or_ge 0 (a x*a y) with pos | nonpos
    · linarith only [mul_le_mul_of_nonneg_left (high x hx y hy pos) pos.le,
        mul_nonneg (sq_nonneg l) (sq_nonneg (a x-a y))]
    linarith only [mul_le_mul_of_nonpos_left (low x hx y hy (Ne.symm eq)) nonpos,
      mul_nonneg (sq_nonneg l) (sq_nonneg (a x+a y))]
  let Q := ∑ x ∈ S, (a x)^2
  have row (x) (hx : x ∈ S) :
      (∑ y ∈ S, a x*a y*‖x-y‖^2) ≤ l^2 * (((S.card:ℝ)*(a x)^2 + Q)/200 - (a x)^2) := by
    refine (sum_le_sum (each x hx)).trans_eq ?_
    rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum, mass, mul_zero, zero_add,
      ← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul,
      sum_ite_eq_of_mem' S x (fun _ => (a x)^2) hx]
  have bound : 0 ≤ l^2 * (((S.card:ℝ)/100 - 1)*Q) := by
    refine cancel.symm.trans_le ((sum_le_sum row).trans_eq ?_)
    rw [← mul_sum, sum_sub_distrib, ← sum_div, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    unfold Q
    ring
  have neg : (S.card:ℝ)/100 - 1 < 0 := by
    linarith only [show (S.card:ℝ) ≤ 6 by exact_mod_cast small]
  have zero : Q = 0 := le_antisymm
    (nonpos_of_mul_nonneg_right (nonneg_of_mul_nonneg_right bound (pow_pos hl 2)) neg)
    (sum_nonneg fun _ _ => sq_nonneg _)
  intro x hx
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp zero x hx)

end Orient.Faces
