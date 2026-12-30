import Order.WallJetsGlue
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Set Filter Real Topology
open scoped Classical ContDiff
namespace Orient.Swap.Jet.WallJets

variable {x : ℝ}

private def num (t : ℝ) := expNegInvGlue ((t-1/2)/3)

private lemma num_relative (x : ℝ) : Relative x num :=
  glue (g := fun t => (t-1/2)/3) ((contDiffAt_id.sub contDiffAt_const).div_const _)

private lemma below (h : x < 1) : wallWeight x = exp (-ψ x) := by
  have fin : wall x ≠ ⊤ := by
    rw [wall,ite_eq_left h]
    split
    · exact ENNReal.zero_ne_top
    exact ENNReal.ofReal_ne_top
  exact ite_eq_right fin

lemma left_value (h : x ≤ 1/2) : wallWeight x = 1 := by
  rw [wallWeight,wall,ite_eq_left h]
  simp

lemma right_value (h : 1 ≤ x) : wallWeight x = 0 := by
  rw [wallWeight,wall,ite_eq_right (show ¬ x ≤ 1/2 by linarith),ite_eq_right (not_lt.mpr h)]
  simp

private lemma psi_smooth (h : x < 1) : ContDiffAt ℝ 9 ψ x := by
  have hd : ContDiffAt ℝ 9 (fun t : ℝ => (1-t)^8) x :=
    (contDiffAt_const.sub contDiffAt_id).pow _
  refine ((num_relative x).smooth.div hd (pow_ne_zero _ (sub_pos.mpr h).ne')).congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds h] with t ht
  exact ψ_formula ht

-- Peel off exp(-1/(1-t)). It vanishes on the right, and the remaining
-- exponent still has a positive numerator in a neighborhood of 1.
private def remainder (t : ℝ) := num t - (1-t)^7

private lemma rem_pos : 0 < remainder 1 := by
  rw [remainder,sub_self,zero_pow (by decide : 7 ≠ 0),sub_zero]
  exact expNegInvGlue.pos_of_pos (by norm_num)

private lemma right_factor (h : 0 < remainder x) :
    wallWeight x = expNegInvGlue (1-x) * expNegInvGlue ((1-x)^8 / remainder x) := by
  rcases lt_or_ge x 1 with hx|hx
  · have p := sub_pos.mpr hx
    have q := div_pos (pow_pos p 8) h
    rw [below hx,ψ_formula hx]
    change exp (-(num x / (1-x)^8)) = _
    rw [expNegInvGlue,ite_eq_right (not_le.mpr p),expNegInvGlue,ite_eq_right (not_le.mpr q),
      ← exp_add,inv_div,remainder]
    congr 1
    field_simp
    ring
  rw [right_value hx,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hx),zero_mul]

private lemma right_end : Relative 1 wallWeight := by
  have d : ContDiffAt ℝ 9 (fun t : ℝ => 1-t) 1 := contDiffAt_const.sub contDiffAt_id
  have r : ContDiffAt ℝ 9 remainder 1 := (num_relative 1).smooth.sub (d.pow 7)
  have b := (d.pow 8).div r rem_pos.ne'
  refine ((glue d).mul (glue b)).congr ?_
  filter_upwards [r.continuousAt.eventually (lt_mem_nhds rem_pos)] with t ht
  exact right_factor ht

lemma weight_relative (x : ℝ) : Relative x wallWeight := by
  rcases lt_trichotomy x 1 with h|rfl|h
  · have s : ContDiffAt ℝ 9 wallWeight x := by
      refine (Real.contDiff_exp.contDiffAt.comp x (psi_smooth h).neg).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h] with t ht
      exact below ht
    exact positive s ((below h).symm ▸ exp_pos _)
  · exact right_end
  refine (zero x).congr ?_
  filter_upwards [lt_mem_nhds h] with t ht
  exact right_value ht.le

-- The extended divided difference is analytic and equals 1 at zero.
private lemma slope_smooth : ContDiffAt ℝ 9 (dslope exp 0) 0 := by
  obtain ⟨p,hp⟩ := (analyticAt_rexp : AnalyticAt ℝ exp 0)
  exact (show AnalyticAt ℝ (dslope exp 0) 0 from
    ⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩).contDiffAt

private lemma slope_identity (t : ℝ) : 1-exp (-t) = t * dslope exp 0 (-t) := by
  have h := sub_smul_dslope exp 0 (-t)
  rw [sub_zero,smul_eq_mul,exp_zero,neg_mul] at h
  linarith

private lemma left_end (h : x ≤ 1/2) : Relative x (fun t => 1-wallWeight t) := by
  have hx : x < 1 := by linarith
  have e : -ψ x = 0 := by rw [ψ,wall,ite_eq_left h,ENNReal.toReal_zero,neg_zero]
  let u := fun t => dslope exp 0 (-ψ t) / (1-t)^8
  have pos : 0 < u x := by
    unfold u
    rw [e,dslope_same,Real.deriv_exp,exp_zero]
    exact div_pos one_pos (pow_pos (sub_pos.mpr hx) _)
  have ds : ContDiffAt ℝ 9 (dslope exp 0) (-ψ x) := by rw [e]; exact slope_smooth
  have smooth : ContDiffAt ℝ 9 u x :=
    (ds.comp x (psi_smooth hx).neg).div ((contDiffAt_const.sub contDiffAt_id).pow _)
      (pow_ne_zero _ (sub_pos.mpr hx).ne')
  refine ((num_relative x).mul (positive smooth pos)).congr ?_
  filter_upwards [gt_mem_nhds hx] with t ht
  change 1-wallWeight t = num t * (dslope exp 0 (-ψ t) / (1-t)^8)
  rw [below ht,slope_identity,ψ_formula ht,num]
  ring

lemma complement_relative (x : ℝ) : Relative x (fun t => 1-wallWeight t) := by
  rcases le_or_gt x (1/2) with h|h
  · exact left_end h
  refine positive (contDiffAt_const.sub (weight_relative x).smooth) (sub_pos.mpr ?_)
  rcases lt_or_ge x 1 with hx|hx
  · rw [below hx,exp_lt_one_iff,neg_lt_zero,ψ_formula hx]
    exact div_pos (expNegInvGlue.pos_of_pos (by linarith)) (pow_pos (sub_pos.mpr hx) _)
  rw [right_value hx]
  exact zero_lt_one

lemma flat (x : ℝ) (out : x ∉ Icc (1/2:ℝ) 1) :
    ∃ c : ℝ, wallWeight =ᶠ[𝓝 x] fun _ => c := by
  rcases lt_or_ge x (1/2) with h|h
  · exact ⟨1,(gt_mem_nhds h).mono fun _ ht => left_value ht.le⟩
  have hi : 1 < x := lt_of_not_ge fun e => out ⟨h,e⟩
  exact ⟨0,(lt_mem_nhds hi).mono fun _ ht => right_value ht.le⟩

end Orient.Swap.Jet.WallJets
