import Order.MixedYoung
import Order.FieldMean

noncomputable section
open LJ Real Set
namespace Orient.Vib.Mod
open Concrete FinVol

variable {M : ℕ} {J : Set ℝ} {A x y ε : ℝ}

theorem score_work (cv : Convex ℝ J) (F : ℝ × Field M → ℝ) (ha : 0 < A)
    (sm : ∀ x ∈ J, ∀ u, ContDiffAt ℝ 2 F (x,u))
    (b : ∀ x ∈ J, ∀ u h v, |D₂ F (x,u) (h,v) (h,v)| ≤ A*(h^2*(sites M+edges u)+edges v))
    (hx : x ∈ J) (hy : y ∈ J) (u v : Field M) (he : 0 < ε) (t : ℝ) (ht : |x-y| < t) :
    t * |fderiv ℝ F (y,v) (1,0) - fderiv ℝ F (x,u) (1,0)| ≤
      2*(A+A^2/ε)*t^2*((sites M+edges u)+(sites M+edges v)) + ε*edges (v-u) := by
  obtain ⟨z, hz, r, hr, eq⟩ := mean_derivative cv F sm hx hy u v (1, 0)
  have ht₀ := (abs_nonneg (x-y)).trans ht.le
  have hn : 0 ≤ sites M := sq_nonneg _
  have size : sites M + edges r ≤ 2 * ((sites M + edges u) + (sites M + edges v)) := by
    linarith only [hr, hn]
  have zero : edges (0 : Field M) = 0 := by simpa using edges_smul u 0
  have diag : |D₂ F (z,r) (1,0) (1,0)| ≤ A * (sites M + edges r) := by
    simpa only [one_pow, one_mul, zero, add_zero] using b z hz r 1 0
  have pure : t * |(y-x) * D₂ F (z,r) (1,0) (1,0)| ≤ A*t^2*(sites M + edges r) := by
    rw [abs_mul, abs_sub_comm y x]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul ht.le diag (abs_nonneg _) ht₀) ht₀).trans_eq ?_
    ring
  have mixed := mixed_young (sm z hz r) ha (b z hz r) he t (v-u)
  rw [abs_mul, abs_of_nonneg ht₀] at mixed
  have sym : D₂ F (z,r) (0,v-u) (1,0) = D₂ F (z,r) (1,0) (0,v-u) :=
    (sm z hz r).isSymmSndFDerivAt (by simp) _ _
  rw [eq, show (y-x, v-u) = (y-x) • ((1,0) : ℝ × Field M) + (0, v-u) by simp,
    map_add, add_apply, map_smul, smul_apply, smul_eq_mul, sym]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) ht₀).trans ?_
  rw [mul_add]
  refine (add_le_add pure mixed).trans ?_
  linarith only [mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ (A + A^2/ε)*t^2)]

theorem force_work (cv : Convex ℝ J) (F : ℝ × Field M → ℝ) (ha : 0 < A)
    (sm : ∀ x ∈ J, ∀ u, ContDiffAt ℝ 2 F (x,u))
    (b : ∀ x ∈ J, ∀ u h v, |D₂ F (x,u) (h,v) (h,v)| ≤ A*(h^2*(sites M+edges u)+edges v))
    (hx : x ∈ J) (hy : y ∈ J) (u w : Field M) (he : 0 < ε) (t : ℝ) (ht : |x-y| < t) :
    |fderiv ℝ F (y,u) (0,w) - fderiv ℝ F (x,u) (0,w)| ≤
      4*(A^2/ε)*t^2*(sites M+edges u) + ε*edges w := by
  obtain ⟨z, hz, r, hr, eq⟩ := mean_derivative cv F sm hx hy u u (0, w)
  have hn : 0 ≤ sites M := sq_nonneg _
  have size : sites M + edges r ≤ 4 * (sites M + edges u) := by linarith only [hr, hn]
  have step : (y-x)^2 ≤ t^2 := by
    rw [← sq_abs (y-x), abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) ht.le _
  rw [eq, sub_self, show (y-x, (0 : Field M)) = (y-x) • ((1,0) : ℝ × Field M) by simp,
    map_smul, smul_apply, smul_eq_mul]
  refine (mixed_young (sm z hz r) ha (b z hz r) he (y-x) w).trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left step (by positivity : 0 ≤ A^2/ε))
    size (add_nonneg hn (edges_nn r)) (by positivity)).trans_eq ?_
  ring

end Orient.Vib.Mod
