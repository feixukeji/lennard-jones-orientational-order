import Orient.Vib.Fin.Homogeneous

/-! The zero tilt on a complete torus. Reflect the entire constant mode,
then use equality of the one-site marginal integrals. -/
noncomputable section
open LJ MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal
namespace Orient.Vib.FinVol

variable {M : ℕ} {w : Field M → ℝ} {t : ℝ}

lemma reflect_squares (h : (univ : Finset (Sites M)).Nonempty) (u : Field M) :
    squares (reflect univ u) = squares u := by
  let m := mean univ u
  have p : ((univ : Finset (Sites M)).card:ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_pos.mpr h).ne'
  have e : ∑ i, u i = ((univ : Finset (Sites M)).card:ℝ) • m :=
    (smul_inv_smul₀ p _).symm
  have eq (i) : ‖reflect univ u i‖^2 = ‖u i‖^2 - 4*⟪u i,m⟫ + 4*‖m‖^2 := by
    change ‖u i + -(m+m)‖^2 = _
    rw [norm_add_sq_real,norm_neg,norm_add_sq_real,inner_neg_right,inner_add_right,
      real_inner_self_eq_norm_sq]
    ring
  simp only [squares,eq,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_inner,sum_const,
    nsmul_eq_mul,e,real_inner_smul_left,real_inner_self_eq_norm_sq]
  ring

lemma weighted_sq_int (h : Weight w) (ht : 0 < t) :
    Integrable (fun u => squares u*weighted w t u) := by
  have hp := half_pos ht
  have m := (show Measurable (squares (M := M)) by unfold squares; fun_prop).mul (h.measurable t)
  refine ((gauss_field hp M).const_mul (t/2)⁻¹).mono' m.aestronglyMeasurable ?_
  refine .of_forall fun u => ?_
  have p : 0 ≤ squares u := by unfold squares; positivity
  change ‖squares u*weighted w t u‖ ≤ (t/2)⁻¹ * Real.exp (-(t/2)*squares u)
  rw [norm_mul,Real.norm_of_nonneg p,le_inv_mul_iff₀ hp,← mul_assoc]
  refine (mul_le_mul (show t/2*squares u ≤ Real.exp (t/2*squares u) by
    linarith [Real.add_one_le_exp (t/2*squares u)])
    (h.upper t u) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  exact le_of_eq (by ring)

namespace Homogeneous
variable (h : Homogeneous w)
include h

lemma trace_site (ht : 0 < t) (i : Sites M) :
    trace w t = (∫ u : Field M, ‖u i‖^2*weighted w t u)/partition w t := by
  have p : 0 < (M:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt i.1.isLt)
  have g (j : Sites M) : Integrable (fun u : Field M => ‖u j‖^2*weighted w t u) := by
    have e := h.measurable t
    refine (weighted_sq_int h.toWeight ht).mono_nonneg (by fun_prop)
      (.of_forall fun u => mul_nonneg (sq_nonneg _) (h.nn t u)) ?_
    exact .of_forall fun u => mul_le_mul_of_nonneg_right
      (single_le_sum (f := fun k => ‖u k‖^2) (fun _ _ => sq_nonneg _) (mem_univ j)) (h.nn t u)
  unfold trace squares
  simp_rw [sum_mul]
  rw [integral_finsetSum _ (fun j _ => g j)]
  have q (j : Sites M) := h.integral_site (t := t) j i (fun v => ‖v‖^2)
  simp_rw [q]
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ]
  simp only [smul_eq_mul,Nat.cast_mul]
  field_simp

lemma center (ht : 0 < t) (i : Sites M) (v : Plane) :
    (∫ u : Field M, ⟪v,u i⟫*weighted w t u) = 0 := by
  have hp := univ_nonempty_iff.mpr (show Nonempty (Sites M) from ⟨i⟩)
  let f := fun u : Field M => ⟪v,mean univ u⟫*weighted w t u
  have z : (∫ u, f u) = 0 := by
    by_cases hi : Integrable f
    · have e (u) : f (reflect univ u) = -f u := by
        have a : w (reflect univ u) = w u := h.uniform _ _
        simp only [f,reflected_mean hp,weighted,a,reflect_squares hp,inner_neg_right,neg_mul]
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
        lintegral_reflect volume _ (reflect_twice hp)]
      simp only [e,sub_self]
    exact integral_undef hi
  have g (j : Sites M) : Integrable (fun u : Field M => ⟪v,u j⟫*weighted w t u) := by
    have e := h.measurable t
    refine (((h.integrable ht).const_mul (‖v‖^2)).add (weighted_sq_int h.toWeight ht)).mono'
      (((show Continuous (fun u : Field M => ⟪v,u j⟫) by fun_prop).measurable.mul e).aestronglyMeasurable) ?_
    refine .of_forall fun u => ?_
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (h.nn t u)]
    change _ ≤ ‖v‖^2*weighted w t u+squares u*weighted w t u
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (h.nn t u)
    refine (abs_real_inner_le_norm v (u j)).trans ?_
    have a : ‖u j‖^2 ≤ squares u :=
      single_le_sum (f := fun k => ‖u k‖^2) (fun _ _ => sq_nonneg _) (mem_univ j)
    nlinarith [sq_nonneg (‖v‖-‖u j‖)]
  have q (j : Sites M) := h.integral_site (t := t) j i (fun x => ⟪v,x⟫)
  simp only [f,mean,LinearMap.coe_mk,AddHom.coe_mk,real_inner_smul_right,inner_sum,
    mul_assoc,sum_mul] at z
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => g j)] at z
  simp_rw [q] at z
  have p : ((univ : Finset (Sites M)).card:ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_pos.mpr hp).ne'
  rw [sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ p] at z
  exact z

end Homogeneous
end Orient.Vib.FinVol
