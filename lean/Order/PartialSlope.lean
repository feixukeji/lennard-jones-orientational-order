import Order.SlopeSize

noncomputable section
open LJ Real Set Filter Topology
namespace Orient.Vib.Mod
open Concrete FinVol

variable {M : ℕ} {J : Set ℝ} {x y B : ℝ}

lemma partial_derivatives (F : ℝ × Field M → ℝ) (u : Field M)
    (sm : ContDiffAt ℝ 2 F (x,u)) :
    let f := fun t => F (t,u)
    ContDiffAt ℝ 2 f x ∧ deriv f x = fderiv ℝ F (x,u) (1,0) ∧
      deriv (deriv f) x = D₂ F (x,u) (1,0) (1,0) := by
  intro f
  have line : Line (fun t => f (x+t)) (fderiv ℝ F (x,u) (1,0)) (D₂ F (x,u) (1,0) (1,0)) := by
    refine (Line.along sm (1,0)).congr (.of_forall fun t => ?_)
    exact congrArg F (Prod.ext (by simp) (by simp))
  have shift (g : ℝ → ℝ) : deriv (fun t => g (x+t)) = fun t => deriv g (x+t) :=
    funext (deriv_comp_const_add g x)
  refine ⟨sm.comp x (f := fun t : ℝ => (t,u)) (by fun_prop), ?_, ?_⟩
  · simpa only [shift, add_zero] using line.first.deriv
  · simpa only [shift, add_zero] using line.second.deriv

theorem spacing_remainder (cv : Convex ℝ J) (f : ℝ → ℝ)
    (sm : ∀ x ∈ J, ContDiffAt ℝ 2 f x) (hb : ∀ x ∈ J, |deriv (deriv f) x| ≤ B)
    (hx : x ∈ J) (hy : y ∈ J) :
    |f y-f x-(y-x)*deriv f x| ≤ B*(y-x)^2 := by
  have nn := (abs_nonneg _).trans (hb x hx)
  have sub : uIcc x y ⊆ J := cv.ordConnected.uIcc_subset hx hy
  have diff (z) (hz : z ∈ J) : DifferentiableAt ℝ (deriv f) z :=
    ((sm z hz).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have bound (z) (hz : z ∈ uIcc x y) : ‖deriv f z - deriv f x‖ ≤ B*|y-x| := by
    have lip := cv.norm_image_sub_le_of_norm_deriv_le diff
      (fun t ht => by rw [Real.norm_eq_abs]; exact hb t ht) hx (sub hz)
    rw [Real.norm_eq_abs (z-x)] at lip
    exact lip.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hz) nn)
  let R := fun t => f t - f x - (t-x)*deriv f x
  have slope (z) (hz : z ∈ uIcc x y) : HasDerivWithinAt R (deriv f z - deriv f x) (uIcc x y) z := by
    have lin : HasDerivAt (fun t => (t-x)*deriv f x) (deriv f x) z := by
      simpa only [one_mul] using ((hasDerivAt_id' z).sub_const x).mul_const (deriv f x)
    have d := (sm z (sub hz)).differentiableAt (by norm_num)
    exact ((d.hasDerivAt.sub_const (f x)).sub lin).hasDerivWithinAt
  have h := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun t => deriv f t - deriv f x) slope bound left_mem_uIcc right_mem_uIcc
  rw [show R x = 0 by simp [R], sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_assoc, ← pow_two, sq_abs] at h
  exact h

end Orient.Vib.Mod
