import Orient.Swap.Wall
import Orient.Swap.Strip
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The radial numerator after clearing `(1-‖x‖²)^8` is smooth even
at zero. Bound its derivatives on the entire closed unit ball. -/
noncomputable section
open Set Metric Filter Topology
namespace Orient.Swap

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def q (x : E) := 1 - ‖x‖^2
private def num (x : E) := expNegInvGlue ((‖x‖-1/2)/3) * (1+‖x‖)^8

private lemma qC : ContDiff ℝ 2 (q : E → ℝ) :=
  contDiff_const.sub (contDiff_id.norm_sq ℝ)

private lemma numC : ContDiff ℝ 2 (num : E → ℝ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0:E) (by norm_num : (0:ℝ) < 1/2)] with y hy
    have h := mem_ball_zero_iff.mp hy
    simp only [num,expNegInvGlue.zero_of_nonpos (show (‖y‖-1/2)/3 ≤ 0 by linarith),zero_mul]
  have hn : ContDiffAt ℝ 2 (fun y : E => ‖y‖) x := contDiffAt_id.norm ℝ hx
  exact (expNegInvGlue.contDiff.contDiffAt.comp x ((hn.sub contDiffAt_const).div_const _)).mul
    ((contDiffAt_const.add hn).pow _)

omit [InnerProductSpace ℝ E] in
private lemma formula {x : E} (hx : ‖x‖ < 1) : ψ ‖x‖ = num x / q x ^ 8 := by
  have hn := norm_nonneg x
  rw [ψ_formula hx,num,q,show 1-‖x‖^2 = (1-‖x‖)*(1+‖x‖) by ring,mul_pow]
  field_simp

private def dnum (x : E) : E →L[ℝ] ℝ :=
  q x • fderiv ℝ num x - (8*num x) • fderiv ℝ q x

private lemma dnumC : ContDiff ℝ 1 (dnum : E → E →L[ℝ] ℝ) := by
  have a : ContDiff ℝ 1 (q : E → ℝ) := qC.of_le (by norm_num)
  have b : ContDiff ℝ 1 (num : E → ℝ) := numC.of_le (by norm_num)
  exact (a.smul (numC.fderiv_right (by norm_num))).sub
    ((contDiff_const.mul b).smul (qC.fderiv_right (by norm_num)))

private def slope (x v : E) := dnum x v / q x ^ 9

private def second (x v : E) :=
  fderiv ℝ dnum x v v * q x - 9 * dnum x v * fderiv ℝ q x v

private lemma der₁ (y v : E) (t : ℝ) (h : 0 < q (y+t • v)) :
    HasDerivAt (fun s : ℝ => num (y+s • v) / q (y+s • v)^8) (slope (y+t • v) v) t := by
  have a := (numC.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (segment_deriv y v t)
  have b := (qC.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (segment_deriv y v t)
  convert! a.div (b.pow 8) (pow_ne_zero _ h.ne') using 1
  simp only [slope,dnum,sub_apply,smul_apply,smul_eq_mul]
  norm_num
  field_simp

private lemma der₂ (y v : E) (t : ℝ) (h : 0 < q (y+t • v)) :
    HasDerivAt (fun s : ℝ => slope (y+s • v) v) (second (y+t • v) v / q (y+t • v)^10) t := by
  have a := (dnumC.differentiable_one _).hasFDerivAt.comp_hasDerivAt t (segment_deriv y v t)
  have b := (qC.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (segment_deriv y v t)
  convert! (a.clm_apply (hasDerivAt_const t v)).div (b.pow 9) (pow_ne_zero _ h.ne') using 1
  simp only [second,map_zero,add_zero]
  norm_num
  field_simp

variable [FiniteDimensional ℝ E]

private lemma second_le : ∃ K : ℝ, 0 < K ∧ ∀ x v : E, ‖x‖ ≤ 1 → |second x v| ≤ K*‖v‖^2 := by
  let M := fun x : E => ‖fderiv ℝ dnum x‖ * |q x| + 9 * ‖dnum x‖ * ‖fderiv ℝ q x‖
  have mc : Continuous M :=
    ((dnumC.continuous_fderiv one_ne_zero).norm.mul qC.continuous.abs).add
      ((continuous_const.mul dnumC.continuous.norm).mul (qC.continuous_fderiv (by norm_num)).norm)
  obtain ⟨K,b⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn mc.continuousOn
  refine ⟨|K|+1,by positivity,fun x v hx => ?_⟩
  have l : M x ≤ |K|+1 := by
    have := b x (mem_closedBall_zero_iff.mpr hx)
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self K,le_abs_self (M x)]
  apply le_trans _ (mul_le_mul_of_nonneg_right l (sq_nonneg _))
  unfold second
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 9)]
  have h₁ := (fderiv ℝ dnum x v).le_of_opNorm_le (fderiv ℝ dnum x |>.le_opNorm v) v
  have h₂ := (dnum x).le_opNorm v
  have h₃ := (fderiv ℝ q x).le_opNorm v
  simp only [Real.norm_eq_abs] at h₁ h₂ h₃
  refine (add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
    (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 9)) h₃
      (abs_nonneg _) (by positivity))).trans_eq ?_
  unfold M
  ring

theorem wall_taylor : ∃ K : ℝ, 0 < K ∧ ∀ y : E, ‖y‖ < 1 →
    ∀ v : E, ‖v‖ < (1-‖y‖)/2 →
      ψ ‖y+v‖ ≤ ψ ‖y‖ + slope y v + K/(1-‖y‖)^10*‖v‖^2 := by
  obtain ⟨K,hK,b⟩ := second_le (E := E)
  refine ⟨K*2^10,by positivity,fun y hy v hv => ?_⟩
  have pos := sub_pos.mpr hy
  have small (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖y+t • v‖ < 1 ∧ (1-‖y‖)/2 ≤ q (y+t • v) := by
    have e := norm_add_le y (t • v)
    rw [norm_smul,Real.norm_of_nonneg ht.1] at e
    have a := mul_le_of_le_one_left (norm_nonneg v) ht.2
    unfold q
    constructor
    · linarith
    nlinarith [norm_nonneg (y+t • v)]
  have qp (t) (ht : t ∈ Icc (0:ℝ) 1) := (half_pos pos).trans_le (small t ht).2
  obtain ⟨t,ht,e⟩ := mvt zero_lt_one fun t ht => der₁ y v t (qp t ht)
  obtain ⟨s,hs,g⟩ := mvt ht.1 fun s hs => der₂ y v s (qp s ⟨hs.1,hs.2.trans ht.2.le⟩)
  have l := small s ⟨hs.1.le,hs.2.le.trans ht.2.le⟩
  have l' := (le_abs_self _).trans (b (y+s • v) v l.1.le)
  have bound : second (y+s • v) v / q (y+s • v)^10 ≤ K*2^10/(1-‖y‖)^10*‖v‖^2 := by
    refine (div_le_div₀ (by positivity) l' (pow_pos (half_pos pos) 10)
      (pow_le_pow_left₀ (half_pos pos).le l.2 10)).trans_eq ?_
    field_simp
  have endpt := (small 1 ⟨zero_le_one,le_rfl⟩).1
  rw [one_smul] at endpt
  rw [formula endpt,formula hy]
  simp only [sub_zero,zero_smul,add_zero,one_smul,one_mul] at e g
  have cost := (mul_le_mul_of_nonneg_left bound ht.1.le).trans
    (mul_le_of_le_one_left (by positivity) ht.2.le)
  linarith

def wallH (y : E) : ℝ :=
  if 1/4 ≤ ‖y‖ then ((1-‖y‖)^10)⁻¹ else 0

/-- The two-output wall estimate before summing over tests in the strip.
In particular it is uniform as the source argument approaches the wall. -/
theorem wall_change : ∃ K : ℝ, 0 < K ∧ ∀ x y u : E, ∀ a b : ℝ,
    0 < a → 0 < b → a+b = 1 → ‖x‖ < 1 → ‖y‖ < 1 →
    ‖u‖ < min a b * ((1-‖y‖)/4) →
    ‖a • x+b • y+u‖ < 1 ∧ ‖b • x+a • y-u‖ < 1 ∧
    ψ ‖a • x+b • y+u‖ + ψ ‖b • x+a • y-u‖ ≤
      ψ ‖x‖ + ψ ‖y‖ + K*wallH y*‖u‖^2/(a*b) := by
  obtain ⟨K,hk,h⟩ := wall_taylor (E := E)
  refine ⟨K,hk,fun x y u a b ha hb eq hx hy hu => ?_⟩
  have l := sub_pos.mpr hy
  have hu' := hu.trans_le (mul_le_mul_of_nonneg_left (show (1-‖y‖)/4 ≤ 1-‖y‖ by linarith)
    (le_min ha.le hb.le))
  have small (t : ℝ) (ht : t = -a⁻¹ ∨ t = b⁻¹) : ‖t • u‖ < (1-‖y‖)/4 := by
    rw [norm_smul,Real.norm_eq_abs]
    rcases ht with rfl|rfl
    · rw [abs_neg,abs_of_pos (inv_pos.mpr ha),inv_mul_lt_iff₀ ha]
      exact hu.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    rw [abs_of_pos (inv_pos.mpr hb),inv_mul_lt_iff₀ hb]
    exact hu.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  by_cases near : 1/4 ≤ ‖y‖
  · refine wall_pair (d := slope y u) ha hb eq hx hy hu' fun t ht => ?_
    have g := h y hy (t • u) (by linarith [small t ht])
    rw [slope,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at g
    rw [slope,wallH,ite_eq_left near]
    exact g.trans_eq (by ring)
  refine wall_pair (d := 0) ha hb eq hx hy hu' fun t ht => ?_
  have half : ‖y+t • u‖ ≤ 1/2 :=
    (norm_add_le _ _).trans (by linarith [small t ht,norm_nonneg y])
  have half' : ‖y‖ ≤ 1/2 := by linarith
  simp only [ψ,wall,ite_eq_left half,ite_eq_left half',wallH,ite_eq_right near,
    mul_zero,zero_mul,add_zero,le_refl]

end Orient.Swap
