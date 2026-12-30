import Orient.Swap.Step
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.Convex

/-! §7.4. Convexity and strict feasibility for the actual wall. The
two Taylor remainders are charged at the ideal argument only. -/
noncomputable section
open Set Polynomial
namespace Orient.Swap

lemma glue_convex : ConvexOn ℝ (Iio (1/2)) expNegInvGlue := by
  refine convexOn_of_deriv2_nonneg' (convex_Iio _)
    ((show ContDiff ℝ 1 expNegInvGlue from expNegInvGlue.contDiff).differentiable_one.differentiableOn)
    ?_ ?_
  · rw [← iteratedDeriv_one,deriv_glue]
    exact (expNegInvGlue.differentiable_polynomial_eval_inv_mul _).differentiableOn
  intro x hx
  rw [← iteratedDeriv_eq_iterate,deriv_glue]
  by_cases e : x ≤ 0
  · simp [expNegInvGlue.zero_of_nonpos e]
  have h : 2 ≤ x⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (not_le.mp e)]
    simpa [one_div] using (le_of_lt (show x < 1/2 from hx))
  have eq : (pol 2).eval x⁻¹ = x⁻¹^2*(x⁻¹^2-2*x⁻¹) := by
    simp [pol,derivative_pow]
  simp only [eq]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith)) (expNegInvGlue.nonneg _)

def ψ (t : ℝ) := (wall t).toReal
private def left (t : ℝ) := expNegInvGlue ((t-1/2)/3)
private def right (t : ℝ) := ((1-t)^8)⁻¹

private lemma ψ_eq {t : ℝ} (ht : t < 1) : ψ t = left t * right t := by
  unfold ψ wall left right
  by_cases h : t ≤ 1/2
  · rw [ite_eq_left h,expNegInvGlue.zero_of_nonpos (show (t-1/2)/3 ≤ 0 by linarith),
      zero_mul,ENNReal.toReal_zero]
  have g : 0 < (t-1/2)/3 := by linarith
  rw [ite_eq_right h,ite_eq_left ht,ENNReal.toReal_ofReal (by positivity),
    expNegInvGlue,ite_eq_right (not_le.mpr g),inv_div,neg_div,div_eq_mul_inv (Real.exp _)]

lemma ψ_formula {t : ℝ} (ht : t < 1) :
    ψ t = expNegInvGlue ((t-1/2)/3) / (1-t)^8 := by
  rw [ψ_eq ht,div_eq_mul_inv]
  rfl

private lemma left_mono : MonotoneOn left (Iio 1) :=
  fun _ _ _ _ e => expNegInvGlue.monotone (by linarith)

private lemma right_mono : MonotoneOn right (Iio 1) := by
  intro x hx y hy h
  exact inv_anti₀ (pow_pos (sub_pos.mpr hy) _) (pow_le_pow_left₀ (sub_pos.mpr hy).le
    (by linarith) _)

lemma wall_mono : MonotoneOn ψ (Iio 1) := by
  intro x hx y hy h
  rw [ψ_eq hx,ψ_eq hy]
  exact mul_le_mul (left_mono hx hy h) (right_mono hx hy h)
    (by unfold right; positivity) (expNegInvGlue.nonneg _)

lemma wall_convex : ConvexOn ℝ (Iio 1) ψ := by
  have l : ConvexOn ℝ (Iio 1) left := by
    refine ⟨convex_Iio _,?_⟩
    intro x hx y hy a b ha hb e
    have sub {x : ℝ} (h : x ∈ Iio 1) : (x-1/2)/3 ∈ Iio (1/2) := by
      simp only [mem_Iio] at h ⊢
      linarith
    unfold left
    rw [show (a • x + b • y - 1/2)/3 = a • ((x-1/2)/3) + b • ((y-1/2)/3) by
      simp only [smul_eq_mul]; linarith]
    exact glue_convex.2 (sub hx) (sub hy) ha hb e
  have r : ConvexOn ℝ (Iio 1) right := by
    refine ⟨convex_Iio _,?_⟩
    intro x hx y hy a b ha hb e
    have h := (convexOn_zpow (𝕜 := ℝ) (-(8:ℕ) : ℤ)).2
      (show 1-x ∈ Ioi (0:ℝ) from sub_pos.mpr (show x < 1 from hx))
      (show 1-y ∈ Ioi (0:ℝ) from sub_pos.mpr (show y < 1 from hy)) ha hb e
    unfold right
    rw [show 1-(a • x+b • y) = a • (1-x)+b • (1-y) by simp only [smul_eq_mul]; linarith]
    simpa only [zpow_neg,zpow_natCast] using h
  have c := l.mul r (fun _ _ => expNegInvGlue.nonneg _) (fun _ _ => by unfold right; positivity)
    (left_mono.monovaryOn right_mono)
  refine ⟨c.1,?_⟩
  intro x hx y hy a b ha hb e
  rw [ψ_eq hx,ψ_eq hy,ψ_eq (c.1 hx hy ha hb e)]
  exact c.2 hx hy ha hb e

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma wall_mix {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b = 1) :
    ‖a • x + b • y‖ < 1 ∧ ψ ‖a • x + b • y‖ ≤ a*ψ ‖x‖ + b*ψ ‖y‖ := by
  have h := norm_add_le (a • x) (b • y)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb] at h
  have l : a*‖x‖ + b*‖y‖ < 1 := (convex_Iio (1:ℝ)) hx hy ha hb e
  have lt := h.trans_lt l
  exact ⟨lt,(wall_mono lt l h).trans (wall_convex.2 hx hy ha hb e)⟩

/-- Actual mixed arguments are `a • x + b • y + u` and `b • x + a • y - u`.
The common linear coefficient `d` cancels even when the source is near the wall. -/
lemma wall_pair {x y u : E} {a b d H : ℝ} (ha : 0 < a) (hb : 0 < b) (e : a+b = 1)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hu : ‖u‖ < min a b * (1-‖y‖))
    (taylor : ∀ t : ℝ, t = -a⁻¹ ∨ t = b⁻¹ →
      ψ ‖y+t • u‖ ≤ ψ ‖y‖ + t*d + H*t^2*‖u‖^2) :
    ‖a • x+b • y+u‖ < 1 ∧ ‖b • x+a • y-u‖ < 1 ∧
    ψ ‖a • x+b • y+u‖ + ψ ‖b • x+a • y-u‖ ≤ ψ ‖x‖ + ψ ‖y‖ + H*‖u‖^2/(a*b) := by
  have ta : |-a⁻¹| * ‖u‖ < 1-‖y‖ := by
    rw [abs_neg,abs_of_pos (inv_pos.mpr ha),inv_mul_lt_iff₀ ha]
    exact hu.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_pos.mpr hy).le)
  have tb : |b⁻¹| * ‖u‖ < 1-‖y‖ := by
    rw [abs_of_pos (inv_pos.mpr hb),inv_mul_lt_iff₀ hb]
    exact hu.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_pos.mpr hy).le)
  have lt (t : ℝ) (h : |t| * ‖u‖ < 1-‖y‖) : ‖y+t • u‖ < 1 := by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul,Real.norm_eq_abs]
    linarith
  have p := wall_mix hx (lt _ tb) ha.le hb.le e
  have q := wall_mix hx (lt _ ta) hb.le ha.le (by linarith)
  rw [smul_add,smul_inv_smul₀ hb.ne',← add_assoc] at p
  rw [smul_add,neg_smul,smul_neg,smul_inv_smul₀ ha.ne',← add_assoc,← sub_eq_add_neg] at q
  refine ⟨p.1,q.1,(add_le_add p.2 q.2).trans ?_⟩
  rw [← neg_smul]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (taylor _ (.inr rfl)) hb.le))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (taylor _ (.inl rfl)) ha.le))).trans_eq ?_
  field_simp
  linear_combination (a*b*(ψ ‖x‖ + ψ ‖y‖) + H*‖u‖^2)*e

end Orient.Swap
