import Orient.Thin.Switch
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A smooth zero extension at collisions for arbitrary real exponents.
All real powers times the exponential have the same flat extension. -/
noncomputable section
open Filter Topology LJ LJ.Local LJ.Exp
open scoped ContDiff
namespace Orient.Thin

def flatWeight (m n β a t : ℝ) : ℝ :=
  if 0 < t then t ^ a * Real.exp (-β * Gen.V m n t) else 0

variable {m n β : ℝ}

lemma flat_limit (hn : 2 < n) (hm : n < m) (hb : 0 < β) (a : ℝ) :
    Tendsto (flatWeight m n β a) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c,C,hc,_,hv⟩ := V_ge_pow hn hm
  have h0 : -m < 0 := by linarith
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a/(-m)) (β*c)
    (by positivity)).comp (tendsto_rpow_neg_nhdsGT_zero h0)
  have h := ht.mul_const (Real.exp (β*C))
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    simp only [flatWeight,ite_eq_left hx']
    positivity
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    simp only [Function.comp_apply,flatWeight,ite_eq_left hx',← Real.rpow_mul hx'.le,
      mul_div_cancel₀ _ h0.ne,mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith [mul_le_mul_of_nonneg_left (hv x hx') hb.le])) (by positivity)

lemma flat_deriv (hn : 2 < n) (hm : n < m) (hb : 0 < β) (a x : ℝ) :
    HasDerivAt (flatWeight m n β a)
      (a * flatWeight m n β (a-1) x +
        (β*m*n/(m-n)) * (flatWeight m n β (a + (-m-1)) x -
          flatWeight m n β (a + (-n-1)) x)) x := by
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · have hz (b : ℝ) : flatWeight m n β b x = 0 := ite_eq_right hx.not_gt
    simp only [hz,mul_zero,sub_self,add_zero]
    refine (hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with t ht
    exact ite_eq_right (not_lt.mpr ht.le)
  · have hz (b : ℝ) : flatWeight m n β b 0 = 0 := ite_eq_right (lt_irrefl _)
    rw [hz,hz,hz,mul_zero,sub_self,mul_zero,add_zero,hasDerivAt_iff_tendsto_slope_zero,
      ← nhdsLT_sup_nhdsGT,tendsto_sup]
    simp only [zero_add,hz,sub_zero,smul_eq_mul]
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [flatWeight,not_lt.mpr (show t < 0 from ht).le]
    · refine (flat_limit hn hm hb (a-1)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      simp only [flatWeight,ite_eq_left ht', Real.rpow_sub_one ht'.ne',div_eq_inv_mul,mul_assoc]
  · have hV := (((Real.hasDerivAt_rpow_const (p := -m) (Or.inl hx.ne')).const_mul n).sub
      ((Real.hasDerivAt_rpow_const (p := -n) (Or.inl hx.ne')).const_mul m)).div_const (m-n)
    have h := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')).mul ((hV.const_mul (-β)).exp)
    convert h.congr_of_eventuallyEq _ using 1
    · simp only [flatWeight,ite_eq_left hx,Gen.V,Real.rpow_add hx,Pi.sub_apply]
      ring
    · filter_upwards [lt_mem_nhds hx] with t ht
      exact ite_eq_left ht

lemma flat_smooth (hn : 2 < n) (hm : n < m) (hb : 0 < β) (a : ℝ) :
    ContDiff ℝ ∞ (flatWeight m n β a) := by
  have hd (b) : Differentiable ℝ (flatWeight m n β b) := fun x =>
    (flat_deriv hn hm hb b x).differentiableAt
  apply contDiff_infty.mpr
  intro r
  induction r generalizing a with
  | zero => exact contDiff_zero.mpr (hd a).continuous
  | succ r ih =>
    rw [show ((r+1 : ℕ) : WithTop ℕ∞) = r+1 from rfl]
    refine contDiff_succ_iff_deriv.mpr ⟨hd a,by simp,?_⟩
    rw [funext fun x => (flat_deriv hn hm hb a x).deriv]
    exact (contDiff_const.mul (ih _)).add (contDiff_const.mul ((ih _).sub (ih _)))

def boltzmann (m n β : ℝ) (x : Plane) :=
  if x = 0 then 0 else Real.exp (-β * Gen.V m n ‖x‖)

theorem boltzmann_smooth (hn : 6 ≤ n) (hm : n < m) (hb : 0 < β) :
    ContDiff ℝ ∞ (boltzmann m n β) := by
  have he : boltzmann m n β = fun x : Plane => flatWeight (m/2) (n/2) β 0 (‖x‖^2) := by
    funext x
    by_cases h : x = 0
    · simp [boltzmann,h,flatWeight]
    have e (a : ℝ) : (‖x‖^2) ^ (-(a/2)) = ‖x‖ ^ (-a) := by
      rw [← Real.rpow_natCast_mul (norm_nonneg _)]
      congr 1; push_cast; ring
    have hx : 0 < ‖x‖^2 := pow_pos (norm_pos_iff.mpr h) _
    rw [boltzmann,flatWeight,ite_eq_right h,ite_eq_left hx,Real.rpow_zero,one_mul,Gen.V,Gen.V,e,e]
    have h1 : m-n ≠ 0 := by linarith
    have h2 : m/2-n/2 ≠ 0 := by linarith
    congr 2; field_simp
  rw [he]
  exact (flat_smooth (by linarith : 2 < n/2) (by linarith : n/2 < m/2) hb 0).comp
    (contDiff_norm_sq ℝ)

end Orient.Thin
