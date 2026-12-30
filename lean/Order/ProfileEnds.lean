import Order.ProfileRatio
import Orient.Swap.Str.Transfer

noncomputable section
open Real Set
namespace Orient.Swap.Str

theorem profile_extreme {u b : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hb : 0 ≤ b) :
    (u ≤ 2*b → |part u-1| ≤ 2*(4*b)^192) ∧
    (1-u ≤ 2*b → |part u-0| ≤ 2*(4*b)^192) := by
  have den : (1/2:ℝ)^192 ≤ denom u := by
    unfold denom
    rcases le_total (1/2) u with h|h
    · exact (pow_le_pow_left₀ (by norm_num) h _).trans
        (le_add_of_nonneg_left (pow_nonneg (sub_nonneg.mpr hu.2) _))
    exact (pow_le_pow_left₀ (by norm_num) (by linarith : 1/2 ≤ 1-u) _).trans
      (le_add_of_nonneg_right (pow_nonneg hu.1 _))
  have bound (w : ℝ) (hw : 0 ≤ w) (le : w ≤ 2*b) :
      |2*w^192/denom u| ≤ 2*(4*b)^192 := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg zero_le_two (pow_nonneg hw _)) (denom_pos u).le),
      div_le_iff₀ (denom_pos u),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    refine (pow_le_pow_left₀ hw (le.trans_eq (by ring : 2*b = 4*b*(1/2))) 192).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left den (pow_nonneg (by positivity) _)
  have diff (v : ℝ) : |part u-part v| ≤ |theta u-theta v| := by
    rw [part,part,← sub_div,add_sub_add_left_eq_sub,abs_div,abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
    linarith only [sigma_diff u v]
  constructor
  · intro h
    have e : theta u-theta 0 = -(2*u^192/denom u) := by
      rw [show theta 0 = 1 by norm_num [theta,denom],theta,div_sub_one (denom_pos u).ne',← neg_div]
      congr 1
      rw [denom,two_mul]
      abel
    have step := diff 0
    rw [show part 0 = 1 by norm_num [part,sigma,theta,denom],e,abs_neg] at step
    exact step.trans (bound u hu.1 h)
  · intro h
    have e : theta u-theta 1 = 2*(1-u)^192/denom u := by
      rw [show theta 1 = -1 by norm_num [theta,denom],sub_neg_eq_add,theta,
        div_add_one (denom_pos u).ne']
      congr 1
      rw [denom,two_mul]
      abel
    have step := diff 1
    rw [show part 1 = 0 by norm_num [part,sigma,theta,denom],e] at step
    exact step.trans (bound _ (sub_nonneg.mpr hu.2) h)

lemma mix_part (R k : ℕ) (both : Bool) (x y : Concrete.Patch) (v : Lattice) :
    exchange R k both x y v =
      part (coord R k both v) • x v + (1-part (coord R k both v)) • y v := by
  simp only [exchange,White.blend,Pi.smul_apply,Pi.add_apply,scale,Function.comp_apply,
    Pi.sub_apply,part]
  module

end Orient.Swap.Str
