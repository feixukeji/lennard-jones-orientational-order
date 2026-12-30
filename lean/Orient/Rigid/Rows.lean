import Orient.Rigid.Energy
import Orient.Rigid.Plane

open LJ LJ.Local
noncomputable section
namespace Orient.Rigid

def row (A : Op) (i : Fin 2) : Plane := !₂[A E i, A J i]

lemma row_eval (A : Op) (i : Fin 2) (v : Plane) : inner ℝ (row A i) v = A v i := by
  have h : v 0 • E + v 1 • J = v := by apply plane_ext <;> simp [E,J]
  conv_rhs => rw [← h]
  simp [map_add, map_smul, inner_coord, row]
  ring

lemma norm_row (A : Op) (i : Fin 2) : ‖row A i‖ ≤ ‖A‖ := by
  rcases (norm_nonneg (row A i)).eq_or_lt with h|h
  · exact h.ge.trans (norm_nonneg _)
  apply le_of_mul_le_mul_right _ h
  rw [← pow_two, ← real_inner_self_eq_norm_sq, row_eval]
  exact (le_abs_self _).trans ((PiLp.norm_apply_le (A (row A i)) i).trans (A.le_opNorm _))

lemma row_sub (A B : Op) (i : Fin 2) : row (A-B) i = row A i - row B i := by
  apply plane_ext <;> simp [row]

lemma norm_op_sq (A : Op) : ‖A‖^2 ≤ ‖row A 0‖^2 + ‖row A 1‖^2 := by
  rw [← Real.le_sqrt (norm_nonneg _) (by positivity)]
  apply A.opNorm_le_bound (by positivity)
  intro x
  have h (i : Fin 2) : (A x i)^2 ≤ (‖row A i‖ * ‖x‖)^2 := by
    rw [← row_eval, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sq_coord (A x), mul_pow, Real.sq_sqrt (by positivity)]
  linarith [h 0, h 1]

lemma row_zero (a : ℝ) : row (Q a) 0 = rotP (-a) E := by
  apply plane_ext <;> simp [row, Q, E, J, rotP_apply0, rotP_apply1]

lemma row_one (a : ℝ) : row (Q a) 1 = rotJ (row (Q a) 0) := by
  apply plane_ext <;> simp [row,Q,E,J,rotP_apply0,rotP_apply1,rotJ_apply0,rotJ_apply1]

lemma row_unit {c : Plane} (hc : ‖c‖ = 1) : ∃ a, row (Q a) 0 = c := by
  obtain ⟨b,hb⟩ := turn c
  exact ⟨-b, by rw [row_zero,neg_neg]; simpa [hc] using hb⟩

lemma unit_error (A : Op) : (‖row A 0‖-1)^2 ≤ strain A := by
  apply le_ciInf
  intro a
  have h := abs_norm_sub_norm_le (row A 0) (row (Q a) 0)
  have e : ‖row (Q a) 0‖ = 1 := by simp [row_zero]
  rw [e, ← row_sub] at h
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h.trans (norm_row _ _)) _

def defect (A : Op) := row A 0 + rotJ (row A 1)

lemma defect_le (A : Op) : ‖defect A‖^2 ≤ 4 * strain A := by
  rw [← div_le_iff₀' (by norm_num : (0:ℝ) < 4)]
  apply le_ciInf
  intro a
  have rot (v : Plane) : rotJ (rotJ v) = -v := by
    apply plane_ext <;> simp [rotJ_apply0,rotJ_apply1]
  have eq : defect A = row (A-Q a) 0 + rotJ (row (A-Q a) 1) := by
    rw [defect,row_sub,row_sub,row_one,map_sub,rot]; abel
  have h := norm_add_le (row (A-Q a) 0) (rotJ (row (A-Q a) 1))
  rw [← eq, LinearIsometryEquiv.norm_map] at h
  have b : ‖defect A‖ ≤ 2*‖A-Q a‖ := by linarith [norm_row (A-Q a) 0,norm_row (A-Q a) 1]
  linarith [pow_le_pow_left₀ (norm_nonneg _) b 2]

lemma loss_le_rows (A : Op) (a : ℝ) :
    ‖A-Q a‖^2 ≤ 3*‖row A 0 - row (Q a) 0‖^2 + 8*strain A := by
  have h := norm_op_sq (A-Q a)
  rw [row_sub,row_sub,row_one] at h
  have hh := norm_sub_le_norm_sub_add_norm_sub (row A 1) (rotJ (row A 0)) (rotJ (row (Q a) 0))
  have eq : rotJ (row A 1 - rotJ (row A 0)) = defect A := by
    apply plane_ext <;> simp [rotJ_apply0,rotJ_apply1,defect] <;> ring
  rw [← map_sub rotJ, LinearIsometryEquiv.norm_map,
    ← rotJ.norm_map (row A 1 - rotJ (row A 0)),eq] at hh
  linarith [pow_le_pow_left₀ (norm_nonneg _) hh 2,
    sq_nonneg (‖defect A‖ - ‖row A 0 - row (Q a) 0‖),defect_le A]

end Orient.Rigid
