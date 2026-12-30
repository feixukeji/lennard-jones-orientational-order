import Orient.Couple.Curvature
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.L2Space

/-! Quadratic tails and square integrability of the score. -/
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Orient.Couple
variable {d : ℕ} {K : Vec d → ℝ} {P : Measure (Vec d)}

lemma taylor_lower (hk : ContDiff ℝ 2 K) {a : ℝ}
    (ha : ∀ x v, a * ‖v‖^2 ≤ Hess K x v) (x v : Vec d) :
    K x + fderiv ℝ K x v + a/2 * ‖v‖^2 ≤ K (x + v) := by
  let X := fun t : ℝ => x + t • v
  let F := fun t => K (X t) - a/2 * ‖v‖^2 * t^2
  let D := fun t => fderiv ℝ K (X t) v - a * ‖v‖^2 * t
  have hX (t : ℝ) : HasDerivAt X v t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const v).const_add x
  have hD (t : ℝ) : HasDerivAt F (D t) t := by
    have h₁ := (hk.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hX t)
    convert! h₁.sub (((hasDerivAt_id' t).pow 2).const_mul (a/2 * ‖v‖^2)) using 1
    norm_num [D]
    ring
  have hH (t : ℝ) : HasDerivAt D (Hess K (X t) v - a * ‖v‖^2) t := by
    have h₁ := (((hk.fderiv_right (m := 1) (by norm_num)).differentiable_one
      (X t)).hasFDerivAt.comp_hasDerivAt t (hX t))
    simpa only [map_zero, add_zero, zero_add, mul_one] using!
      (h₁.clm_apply (hasDerivAt_const t v)).sub ((hasDerivAt_id' t).const_mul (a*‖v‖^2))
  have hm : Monotone D := monotone_of_deriv_nonneg
    (fun t => (hH t).differentiableAt) (fun t => by rw [(hH t).deriv]; exact sub_nonneg.mpr (ha _ _))
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F D zero_lt_one
    (fun t _ => (hD t).continuousAt.continuousWithinAt) (fun t _ => hD t)
  have hl := hm ht.1.le
  rw [he] at hl
  simp [F, D, X] at hl
  linarith

lemma taylor_upper (hk : SmoothEnergy K) :
    ∃ b : ℝ, 0 < b ∧ ∀ x v, K (x+v) ≤ K x + fderiv ℝ K x v + b * ‖v‖^2 := by
  obtain ⟨hk,a,b,_,h⟩ := hk
  refine ⟨max b 1 / 2, by positivity, fun x v => ?_⟩
  have hd : fderiv ℝ (fun x => -K x) = fun x => -fderiv ℝ K x := by ext; simp
  have h' : ∀ x v, -(max b 1) * ‖v‖^2 ≤ Hess (fun x => -K x) x v := by
    intro y w
    have he := (h y w).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left b 1) (sq_nonneg ‖w‖))
    simp [Hess, hd, neg_mul, he]
  have ht := taylor_lower hk.neg h' x v
  simp only [hd, neg_apply] at ht
  linarith

lemma gaussian_minorant (hk : SmoothEnergy K) :
    ∃ a c : ℝ, 0 < a ∧ ∀ x, a * ‖x‖^2 + c ≤ K x := by
  obtain ⟨hk,a,b,ha,h⟩ := hk
  let A := fderiv ℝ K 0
  refine ⟨a/4, by exact K 0 - ‖A‖^2/a, by positivity, fun x => ?_⟩
  have hl := taylor_lower hk (a := a) (fun x v => (h x v).1) 0 x
  rw [zero_add] at hl
  have he : -A x ≤ ‖A‖ * ‖x‖ := (neg_le_abs _).trans (A.le_opNorm x)
  have hx : ‖A‖ * ‖x‖ ≤ (a/4) * ‖x‖^2 + ‖A‖^2/a := by
    field_simp
    nlinarith only [sq_nonneg (a*‖x‖ - 2*‖A‖)]
  unfold A at *
  linarith

lemma exp_moment (hk : SmoothEnergy K) (hp : Boltzmann K P) :
    Integrable (fun x => Real.exp (K x / 2)) P := by
  obtain ⟨_,Z,hZ,rfl⟩ := hp
  obtain ⟨a,c,ha,h⟩ := gaussian_minorant hk
  have hc := hk.1.continuous
  have hi : Integrable (fun x : Vec d => Real.exp (-(a/2) * ‖x‖^2)) := by
    apply Integrable.of_integral_ne_zero
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
    positivity
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le), smul_eq_mul]
  refine ((hi.const_mul (Real.exp (-c/2))).div_const Z).mono_nonneg
    (by fun_prop) (Eventually.of_forall fun x => by positivity) ?_
  refine Eventually.of_forall fun x => ?_
  rw [div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [h x])) hZ.le

private lemma energy_moment (hk : SmoothEnergy K) (hp : Boltzmann K P) (c : ℝ) :
    Integrable (fun x => 2 * Real.exp (K x/2) - c) P := by
  have := hp.1
  exact ((exp_moment hk hp).const_mul 2).sub (integrable_const _)

lemma coord_L2 (hk : SmoothEnergy K) (hp : Boltzmann K P) (v : Vec d) :
    MemLp (fun x => ⟪v,x⟫) 2 P := by
  obtain ⟨a,c,ha,h⟩ := gaussian_minorant hk
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  refine (((energy_moment hk hp c).div_const a).const_mul (‖v‖^2)).mono_nonneg
    (by fun_prop) (Eventually.of_forall fun _ => sq_nonneg _) ?_
  refine Eventually.of_forall fun x => ?_
  have hu : ‖x‖^2 ≤ (2 * Real.exp (K x/2) - c) / a :=
    (le_div_iff₀ ha).mpr (by linarith [h x, Real.add_one_le_exp (K x/2)])
  have he := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v x) 2
  rw [sq_abs, mul_pow] at he
  exact he.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))

lemma score_L2 (hk : SmoothEnergy K) (hp : Boltzmann K P) (v : Vec d) :
    MemLp (fun x => fderiv ℝ K x v) 2 P := by
  obtain ⟨a,c,ha,h⟩ := gaussian_minorant hk
  obtain ⟨b,hb,hu⟩ := taylor_upper hk
  have hc := hk.1.continuous_fderiv (by norm_num)
  let C := b * ‖v‖^2 + 1
  have hC : 0 < C := by unfold C; positivity
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  refine ((energy_moment hk hp c).const_mul (4*C)).mono_nonneg
    (by fun_prop) (Eventually.of_forall fun _ => sq_nonneg _) ?_
  refine Eventually.of_forall fun x => ?_
  let s := fderiv ℝ K x v
  let r := -s / (2*C)
  have hl := (le_add_of_nonneg_left (mul_nonneg ha.le
    (sq_nonneg ‖x + r • v‖))).trans ((h _).trans (hu x (r • v)))
  rw [map_smul, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hl
  have he : c ≤ K x + r*s + C*r^2 := by
    unfold C s
    nlinarith [sq_nonneg r]
  have he' : r*s + C*r^2 = -(s^2)/(4*C) := by unfold r; field_simp; ring
  rw [add_assoc, he'] at he
  rw [mul_comm (4*C)]
  apply (div_le_iff₀ (by positivity : 0 < 4*C)).mp
  change s^2 / (4*C) ≤ _
  rw [neg_div] at he
  linarith [Real.add_one_le_exp (K x/2)]

end Orient.Couple
