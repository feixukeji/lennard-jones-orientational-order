import Orient.Swap.Mass
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Lemma 8.1: polynomial losses in the logarithm of a cutoff.
Both endpoints, including a flat zero, are included in the estimate. -/
noncomputable section
open Set Polynomial Filter Topology
namespace Orient.Swap

lemma step_glue : stepFn = expNegInvGlue := by
  ext x
  by_cases hx : 0 < x
  · simp [stepFn,expNegInvGlue,hx,not_le.mpr hx,neg_div]
  simp [stepFn,expNegInvGlue,hx,not_lt.mp hx]

lemma step_smooth : step01 = Real.smoothTransition := by
  ext x
  simp only [step01,step_glue,Real.smoothTransition]

def pol : ℕ → ℝ[X]
  | 0 => 1
  | i+1 => X^2 * (pol i - derivative (pol i))

lemma deriv_glue (n : ℕ) : iteratedDeriv n expNegInvGlue =
    fun x => (pol n).eval x⁻¹ * expNegInvGlue x := by
  induction n with
  | zero => simp [pol]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun x => (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (pol n) x).deriv

def coeffSum (p : ℝ[X]) := ∑ i ∈ Finset.range (p.natDegree+1), |p.coeff i|

lemma poly_le (p : ℝ[X]) {x M : ℝ} (h : |x| ≤ M) (hm : 1 ≤ M) {m : ℕ}
    (n : p.natDegree ≤ m) : |p.eval x| ≤ coeffSum p * M^m := by
  rw [eval_eq_sum_range,coeffSum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) h _).trans
    (pow_le_pow_right₀ hm ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans n))) (abs_nonneg _)

private def den (x : ℝ) := expNegInvGlue x + expNegInvGlue (1-x)

private lemma den_pos (x : ℝ) : 0 < den x := Real.smoothTransition.pos_denom x

private lemma den_le (x : ℝ) : den x ≤ 2 := by
  have le (y : ℝ) : expNegInvGlue y ≤ 1 := by
    unfold expNegInvGlue
    split
    · exact zero_le_one
    next h => exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (not_le.mp h).le))
  unfold den
  linarith [le x,le (1-x)]

private lemma den_deriv (i : ℕ) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv i (fun x => (den x)⁻¹) x| ≤ k := by
  have d : ContDiff ℝ i den := expNegInvGlue.contDiff.add
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
  have di : ContDiff ℝ i (fun x => (den x)⁻¹) := d.inv fun x => (den_pos x).ne'
  obtain ⟨K,h⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (di.continuous_iteratedDeriv' i).continuousOn
  exact ⟨|K|,abs_nonneg _,fun x hx => (Real.norm_eq_abs _).symm.le.trans
    ((h x hx).trans (le_abs_self _))⟩

private lemma inv_le_log {x : ℝ} (hx : 0 ≤ x) :
    |x⁻¹| ≤ 2 * (1 + |Real.log (step01 x)|) := by
  rcases hx.eq_or_lt with e|hp
  · rw [← e,inv_zero,abs_zero]
    positivity
  have lower : Real.exp (-2) ≤ den x := by
    have h : expNegInvGlue (1/2) = Real.exp (-2) := by norm_num [expNegInvGlue]
    rw [← h]
    rcases le_total (1/2:ℝ) x with l|l
    · exact (expNegInvGlue.monotone l).trans (le_add_of_nonneg_right (expNegInvGlue.nonneg _))
    exact (expNegInvGlue.monotone (show 1/2 ≤ 1-x by linarith)).trans
      (le_add_of_nonneg_left (expNegInvGlue.nonneg _))
  have bound := Real.log_le_log (Real.exp_pos _) lower
  rw [Real.log_exp] at bound
  have eq : step01 x = Real.exp (-x⁻¹) / den x := by
    rw [step_smooth]
    change expNegInvGlue x / den x = _
    rw [show expNegInvGlue x = Real.exp (-x⁻¹) by simp [expNegInvGlue,not_le.mpr hp]]
  rw [eq,Real.log_div (Real.exp_pos _).ne' (den_pos _).ne',Real.log_exp,
    abs_of_nonneg (inv_nonneg.mpr hp.le)]
  linarith [neg_le_abs (-x⁻¹-Real.log (den x)),abs_nonneg (-x⁻¹-Real.log (den x))]

lemma step_relative (n : ℕ) : ∃ (K : ℝ) (m : ℕ), 0 ≤ K ∧ ∀ x,
    |iteratedDeriv n step01 x| ≤ K * (1+|Real.log (step01 x)|)^m * step01 x := by
  by_cases hn : n = 0
  · refine ⟨1,0,zero_le_one,fun x => ?_⟩
    simp [hn,abs_of_nonneg (step_range x).1]
  choose k hk kb using den_deriv
  let I := Finset.range (n+1)
  let m := ∑ i ∈ I, (pol i).natDegree
  let a := fun i => (n.choose i:ℝ) * (coeffSum (pol i)*2^m) * 2 * k (n-i)
  have cn (i) : 0 ≤ coeffSum (pol i) := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have an (i) : 0 ≤ a i := by
    have := hk (n-i)
    have := cn i
    unfold a
    positivity
  refine ⟨∑ i ∈ I, a i,m,Finset.sum_nonneg fun i _ => an i,fun x => ?_⟩
  have nn := (step_range x).1
  by_cases mem : x ∈ Icc (0:ℝ) 1
  · have factor : step01 = expNegInvGlue * (fun y => (den y)⁻¹) := by
      ext y
      simp only [step_smooth,Real.smoothTransition,den,Pi.mul_apply,div_eq_mul_inv]
    have d : ContDiff ℝ n den := expNegInvGlue.contDiff.add
      (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
    have di : ContDiff ℝ n (fun y => (den y)⁻¹) := d.inv fun y => (den_pos y).ne'
    have e : expNegInvGlue x ≤ 2 * step01 x := by
      have g := mul_le_mul_of_nonneg_right (den_le x) nn
      refine le_trans (le_of_eq ?_) g
      rw [factor,Pi.mul_apply,mul_left_comm,mul_inv_cancel₀ (den_pos _).ne',mul_one]
    conv_lhs => rw [factor,iteratedDeriv_mul expNegInvGlue.contDiff.contDiffAt di.contDiffAt]
    rw [Finset.sum_mul,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i hi => ?_
    have md : (pol i).natDegree ≤ m := Finset.single_le_sum
      (f := fun i => (pol i).natDegree) (fun _ _ => Nat.zero_le _) hi
    have pp := poly_le (pol i) (inv_le_log mem.1)
      (by linarith [abs_nonneg (Real.log (step01 x))]) md
    rw [deriv_glue,abs_mul,abs_mul,abs_mul,abs_of_nonneg (expNegInvGlue.nonneg _),
      Nat.abs_cast]
    have h₁ := mul_le_mul pp e (expNegInvGlue.nonneg _) ((abs_nonneg _).trans pp)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) (n.choose i))
    refine (mul_le_mul h₂ (kb (n-i) x mem) (abs_nonneg _) (le_trans
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (abs_nonneg _) (expNegInvGlue.nonneg _))) h₂)).trans_eq ?_
    rw [mul_pow]
    unfold a
    ring
  have flat : ∃ c : ℝ, step01 =ᶠ[𝓝 x] fun _ => c := by
    simp only [mem_Icc,not_and] at mem
    rcases lt_or_ge x 0 with l|l
    · exact ⟨0,(gt_mem_nhds l).mono fun y hy => step_zero hy.le⟩
    exact ⟨1,(lt_mem_nhds (lt_of_not_ge (mem l))).mono fun y hy => step_one hy.le⟩
  obtain ⟨c,h⟩ := flat
  rw [h.iteratedDeriv_eq,iteratedDeriv_const,ite_eq_right hn,abs_zero]
  exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => an i) (by positivity)) nn

end Orient.Swap
