import Order.PriceBounds
import Order.Horizontals
import Order.GaussianForest

/-! Discard the other two directions and one bond in each row. The
remaining Gaussian integral pays for one massive vertex per row. -/
noncomputable section
open LJ Finset MeasureTheory Real Filter
namespace Orient.Vib.Mod
open Concrete FinVol

variable {M : ℕ} {a : Params} {U : Correction} {x c C : ℝ}

lemma forest_comparison (p : Valid a U x c C M) (k n : ℕ) (f : Sites M → Sites M)
    (u : Field M) (row : (∑ i, ‖u i-u (f i)‖^2) ≤ edges u) :
    weighted (regularBase a U k x n) (startMass M) u ≤
      forestGaussian f univ (c/2) (startMass M) u := by
  have t : 0 ≤ startMass M := by unfold startMass; positivity
  rw [weighted,p.forms.regular_eq p.margin p.reg.choose_spec,← exp_add,forestGaussian,
    ← exp_sum,exp_le_exp,continued]
  have h : ∑ i, (-startMass M*‖u i‖^2 + -(c/2)*‖u i-u (f i)‖^2) ≤
      ∑ i, if f i = i then -startMass M*‖u i‖^2 else -(c/2)*‖u i-u (f i)‖^2 := by
    refine sum_le_sum fun i _ => ?_
    split
    next e => simp [e]
    exact add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  refine le_trans ?_ (h.trans_eq ?_)
  swap
  · refine sum_congr rfl fun i _ => ?_
    by_cases eq : f i = i <;> simp [eq]
  unfold squares
  linarith only [(p.quadratic u).1,active_nonneg a n k u,
    mul_le_mul_of_nonneg_left row p.forms.lo.le]

lemma Valid.upper_partition (p : Valid a U x c C M) (hm : 0 < M) (k n : ℕ) :
    log (partition (regularBase a U k x n (M := M)) (startMass M)) ≤ rowCost c*sites M := by
  obtain ⟨f,exit,num,row⟩ := row_forest hm
  have ht : 0 < startMass M := by unfold startMass; positivity
  have weight := (p.homogeneous k n).toWeight
  obtain ⟨int,eq⟩ := gaussian_forest f exit (half_pos p.forms.lo) ht
  refine le_trans ?_ (row_log hm p.forms.lo f num)
  rw [← eq]
  exact log_le_log (weight.pos ht) (integral_mono (weight.integrable ht) int
    (fun u => forest_comparison p k n f u (row u)))

end Orient.Vib.Mod
