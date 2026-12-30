import Orient.Swap.Str.Metric

/-! The degree-192 profile of §7.2. Factor χ before differentiating it;
there is no square-root singularity at an endpoint. -/
noncomputable section
open Set
namespace Orient.Swap.Str

def denom (t : ℝ) := (1-t)^192 + t^192
def theta (t : ℝ) := ((1-t)^192 - t^192) / denom t
def sigma (t : ℝ) := theta t * |theta t|
def chi (t : ℝ) := 2*((1-t)^96*t^96)/denom t * Real.sqrt (1+theta t^2)

lemma denom_pos (t : ℝ) : 0 < denom t := by
  have e : denom t = ((1-t)^96)^2 + (t^96)^2 := by rw [denom,← pow_mul,← pow_mul]
  rw [e]
  by_cases h : t = 0
  · simp [h]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (pow_ne_zero 96 h))

lemma theta_le (t : ℝ) : |theta t| ≤ 1 := by
  have a : 0 ≤ (1-t)^192 := Even.pow_nonneg (by decide : Even 192) _
  have b : 0 ≤ t^192 := Even.pow_nonneg (by decide : Even 192) _
  rw [theta,abs_div,abs_of_pos (denom_pos t),div_le_iff₀ (denom_pos t),one_mul,denom,abs_le]
  constructor <;> linarith

lemma chi_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < chi t := by
  have a := ht.1
  have b := sub_pos.mpr ht.2
  have c := denom_pos t
  unfold chi
  positivity

lemma sigma_unit (t : ℝ) : sigma t^2+chi t^2 = 1 := by
  have e : ((2*((1-t)^96*t^96))/denom t)^2 = 1-theta t^2 := by
    rw [theta,div_pow,div_pow,eq_sub_iff_add_eq,← add_div,div_eq_iff (pow_ne_zero 2 (denom_pos t).ne')]
    unfold denom
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
    generalize (1-t)^192 = a
    generalize t^192 = b
    ring
  rw [sigma,chi,mul_pow,mul_pow,sq_abs,e,Real.sq_sqrt (by positivity)]
  ring

private lemma smooth_theta : ContDiff ℝ 1 theta := by
  unfold theta
  exact ContDiff.div (by fun_prop) (by unfold denom; fun_prop) fun t => (denom_pos t).ne'

private lemma smooth_chi : ContDiff ℝ 1 chi := by
  unfold chi
  exact ContDiff.mul (ContDiff.div (by fun_prop) (by unfold denom; fun_prop)
    fun t => (denom_pos t).ne') ((contDiff_const.add (smooth_theta.pow 2)).sqrt
      fun t => by positivity)

lemma sigma_diff (s t : ℝ) : |sigma s-sigma t| ≤ 2*|theta s-theta t| := by
  have e := abs_sub_le (theta s*|theta s|) (theta t*|theta s|) (theta t*|theta t|)
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_abs] at e
  unfold sigma
  linarith only [e,mul_le_of_le_one_right (abs_nonneg (theta s-theta t)) (theta_le s),
    mul_le_mul (theta_le t) (abs_abs_sub_abs_le (theta s) (theta t))
      (abs_nonneg _) zero_le_one]

theorem profile_lipschitz :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      |chi s-chi t| ≤ C*|s-t| ∧ |sigma s-sigma t| ≤ C*|s-t| ∧
      |theta s-theta t| ≤ C*|s-t| := by
  obtain ⟨a,ha⟩ := smooth_theta.contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc (0:ℝ) 1) isCompact_Icc
  obtain ⟨b,hb⟩ := smooth_chi.contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc (0:ℝ) 1) isCompact_Icc
  refine ⟨1+2*a+b,by linarith [a.coe_nonneg,b.coe_nonneg],fun s hs t ht => ?_⟩
  have f := ha.dist_le_mul s hs t ht
  have g := hb.dist_le_mul s hs t ht
  simp only [Real.dist_eq] at f g
  have h := abs_nonneg (s-t)
  have i : 0 ≤ (a:ℝ)*|s-t| := by positivity
  have j : 0 ≤ (b:ℝ)*|s-t| := by positivity
  exact ⟨by linarith,by linarith [sigma_diff s t],by linarith⟩

lemma slow_circle {s t y z h : ℝ} (hh : 1 ≤ h)
    (a : s^2+y^2 = 1) (b : t^2+z^2 = 1) (hy : 0 < y) (hz : 0 < z)
    (g : 16*h*|s-t| ≤ 1) (d : 16*h*|y-z| ≤ 1) :
    4*h*|s-t| ≤ max y z := by
  by_cases high : 1/4 ≤ max y z
  · linarith
  have c : |s-t| ≤ 1/16 := by nlinarith [abs_nonneg (s-t)]
  have l : 1 ≤ |s+t| := by
    have k := (abs_le.mp c)
    have y' := (le_max_left y z).trans (le_of_not_ge high)
    rw [le_abs]
    by_contra! p
    have s₁ : -0.6 ≤ s := by linarith
    have s₂ : s ≤ 0.6 := by linarith
    nlinarith
  have e : |s-t| * |s+t| = |y-z| * (y+z) := by
    rw [← abs_mul,show (s-t)*(s+t) = -((y-z)*(y+z)) by linarith,abs_neg,abs_mul,
      abs_of_pos (add_pos hy hz)]
  have k := le_mul_of_one_le_right (abs_nonneg (s-t)) l
  rw [e] at k
  have i := mul_le_mul_of_nonneg_left k (show 0 ≤ h by linarith)
  have j := mul_le_mul_of_nonneg_right d (add_pos hy hz).le
  linarith only [i,j,le_max_left y z,le_max_right y z,hy,hz]

end Orient.Swap.Str
