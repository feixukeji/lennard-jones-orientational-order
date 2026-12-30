import SunHu.Rosette

/-! A nearest vertex argument. From any other star there is a step
which decreases the distance to the target strictly. -/
open LJ LJ.Local Finset Real
open scoped Classical
noncomputable section
namespace SunHu.Rigid

theorem angular_sum (u d : Plane) :
    2*((inner ℝ d u)^2 + (inner ℝ d (rot6 u))^2 +
      (inner ℝ d (rot6 (rot6 u)))^2) = 3*‖u‖^2*‖d‖^2 := by
  rw [rot6_rot6,inner_sub_right,inner_rot6,real_inner_comm u d]
  have e : (√3*cross u d)^2 = 3*(‖u‖^2*‖d‖^2-(inner ℝ u d)^2) := by
    rw [mul_pow,sq_sqrt (by norm_num),cross_sq]
  linarith

theorem aim (u d : Plane) : ∃ k, 0.7*‖u‖*‖d‖ ≤ inner ℝ d (turn k u) := by
  by_contra! h
  have k (i : Fin 6) : (inner ℝ d (turn i u))^2 < (0.7*‖u‖*‖d‖)^2 := by
    have a := h (i+3)
    rw [turn_opp,inner_neg_right] at a
    rw [←sq_abs]
    exact pow_lt_pow_left₀ (abs_lt.mpr ⟨by linarith,h i⟩) (abs_nonneg _) (by decide)
  have a := k 0
  have b := k 1
  have c := k 2
  change (inner ℝ d u)^2 < _ at a
  change (inner ℝ d (rot6 u))^2 < _ at b
  change (inner ℝ d (rot6 (rot6 u)))^2 < _ at c
  linarith [angular_sum u d,sq_nonneg (‖u‖*‖d‖)]

theorem Rosette.towards {l q : ℝ} {s : Finset Plane} (r : Rosette l q s)
    (d : Plane) (h : 1.3*l ≤ ‖d‖) :
    ∃ k, ‖d-r.v k‖ < ‖d‖ := by
  obtain ⟨k,p⟩ := aim (r.v 0) d
  have a := r.close k 0
  rw [zero_add] at a
  have b := abs_real_inner_le_norm d (r.v k-turn k (r.v 0))
  rw [inner_sub_right] at b
  have u : 0.6*l*‖d‖ ≤ inner ℝ d (r.v k) := by
    have w : ‖r.v k - turn k (r.v 0)‖ ≤ 0.01*l := by
      linarith [mul_le_mul_of_nonneg_right r.small r.pos.le]
    linarith [(abs_le.mp b).1,mul_le_mul_of_nonneg_left w (norm_nonneg d),
      mul_le_mul_of_nonneg_right (r.sizes 0).1 (norm_nonneg d),
      mul_nonneg r.pos.le (norm_nonneg d)]
  refine ⟨k,lt_of_not_ge ?_⟩
  intro f
  have e := pow_le_pow_left₀ (norm_nonneg _) f 2
  rw [norm_sub_sq_real] at e
  linarith [pow_le_pow_left₀ (norm_nonneg _) (r.sizes k).2 2,
    mul_le_mul_of_nonneg_left h r.pos.le,sq_pos_of_pos r.pos]

end SunHu.Rigid

