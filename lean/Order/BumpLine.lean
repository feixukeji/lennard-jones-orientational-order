import Orient.Vib.Mod.Cut
import Orient.Vib.Mod.Radial

/-! A one-dimensional chain rule for the radial transition. -/
noncomputable section
open LJ Real Filter Topology
namespace Orient.Vib.Mod
open Concrete

lemma radius_step (x v : Plane) (h : 1 ≤ ‖x‖) :
    ∃ d e, Line (fun t : ℝ => ‖x + t • v‖ - 1) d e ∧
      |d| ≤ ‖v‖ ∧ |e| ≤ 2*‖v‖^2 := by
  obtain ⟨d,e,q,he,eq⟩ := radius_line (norm_pos_iff.mp (zero_lt_one.trans_le h)) v
  refine ⟨d,e,by simpa only [sub_zero] using q.sub (Line.const 1),?_,?_⟩
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sq_abs]
    linarith [mul_nonneg (norm_nonneg x) he]
  rw [abs_of_nonneg he]
  linarith [le_mul_of_one_le_left he h,sq_nonneg d]

lemma step_other (x : ℝ) : 1-step01 x = step01 (1-x) := by
  have d : 0 < stepFn x + stepFn (1-x) := by
    unfold stepFn
    split_ifs <;> first | positivity | linarith
  rw [step01,step01,sub_sub_cancel,add_comm (stepFn (1-x))]
  field_simp
  ring

lemma bump_eq (x : Plane) : bump x = 1-step01 (‖x‖-1) := by
  rw [step_other,bump,cap,fall]
  congr 1
  ring

lemma flat_bump {A M d e : ℝ} {x v : Plane} (ha : 1 ≤ A) (hm : 0 ≤ M)
    (h : Line (fun t : ℝ => ‖x+t • v‖-1) d e)
    (hd : |d| ≤ ‖v‖) (he : |e| ≤ 2*‖v‖^2)
    (p : |deriv step01 (‖x‖-1)| ≤ A*M) (q : |deriv (deriv step01) (‖x‖-1)| ≤ A*M) :
    ∃ b c, Line (fun t : ℝ => bump (x+t • v)) b c ∧
      |b| ≤ 2*A*‖v‖*M ∧ |c| ≤ (2*A*‖v‖)^2*M := by
  have s : ContDiff ℝ 2 step01 := by rw [step_eq]; exact Real.smoothTransition.contDiff
  have m := (Line.const 1).sub (h.comp s)
  simp only [zero_smul,add_zero,zero_sub,pow_two,← mul_assoc] at m
  refine ⟨_,_,m.congr (.of_forall fun t => bump_eq _),?_,?_⟩
  · rw [abs_neg,abs_mul]
    exact (mul_le_mul p hd (abs_nonneg _) ((abs_nonneg _).trans p)).trans
      (by nlinarith [mul_nonneg ((abs_nonneg _).trans p) (norm_nonneg v)])
  rw [abs_neg]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  have a := mul_le_mul p he (abs_nonneg _) ((abs_nonneg _).trans p)
  have b := mul_le_mul q hd (abs_nonneg _) ((abs_nonneg _).trans q)
  have c := mul_le_mul b hd (abs_nonneg _) ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans b)
  refine (add_le_add c a).trans ?_
  have l := mul_le_mul_of_nonneg_right (show 3*A ≤ 4*A^2 by nlinarith)
    (mul_nonneg (sq_nonneg ‖v‖) hm)
  linarith only [l]

end Orient.Vib.Mod
