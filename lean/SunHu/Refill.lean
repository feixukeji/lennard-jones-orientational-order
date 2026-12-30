import SunHu.Bands
import SunHu.Window

/-! §6.1. Survival of the margin after cutting off a displacement
and after independent perturbations. The comparison is uniform even
where the interpolation multiplier reaches one. -/
open Real Filter MeasureTheory
noncomputable section
namespace SunHu.Refill

theorem remainder (C : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ t : ℝ, 0 ≤ t →
      C*(R^(-(1:ℝ)/2)*t^((7:ℝ)/8) + R^(-(7:ℝ)/4)) ≤ t/4+1/(4*R) := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/8)).eventually
      (eventually_ge_atTop (8*C))] with R hr h t ht
  have p := zero_lt_one.trans_le hr
  change 8*C ≤ R^((3:ℝ)/8) at h
  let m := max t R⁻¹
  have k : 0 < m := (inv_pos.mpr p).trans_le (le_max_right _ _)
  have le : m ≤ t+R⁻¹ := max_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_left ht)
  have w : t^((7:ℝ)/8) ≤ m*R^((1:ℝ)/8) := by
    apply (rpow_le_rpow ht (le_max_left _ R⁻¹) (by norm_num : (0:ℝ) ≤ 7/8)).trans
    have z : m^(-(1:ℝ)/8) ≤ R^((1:ℝ)/8) := by
      have q := rpow_le_rpow_of_nonpos (inv_pos.mpr p) (le_max_right t _)
        (by norm_num : -(1:ℝ)/8 ≤ 0)
      rw [Real.inv_rpow p.le,neg_div,Real.rpow_neg p.le,inv_inv] at q
      simpa only [neg_div,m] using q
    rw [show (7:ℝ)/8 = 1+ -1/8 by norm_num,rpow_add k,rpow_one]
    exact mul_le_mul_of_nonneg_left z k.le
  have b : R^((3:ℝ)/8)*(R^(-(1:ℝ)/2)*t^((7:ℝ)/8)) ≤ m := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w
      (by positivity : 0 ≤ R^(-(1:ℝ)/2))) (by positivity : 0 ≤ R^((3:ℝ)/8))).trans
    rw [←mul_assoc,mul_comm m,←mul_assoc,
      ←rpow_add p,←rpow_add p]
    norm_num
  have a : R^((3:ℝ)/8)*R^(-(7:ℝ)/4) ≤ R⁻¹ := by
    rw [←rpow_add p,←rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hr (by norm_num)
  have f := mul_le_mul_of_nonneg_right h (by positivity :
    0 ≤ R^(-(1:ℝ)/2)*t^((7:ℝ)/8) + R^(-(7:ℝ)/4))
  rw [show 1/(4*R) = R⁻¹/4 by ring]
  linarith

theorem margin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R u : ℝ} (hr : 2 ≤ R) (hu : u ∈ Set.Icc (0:ℝ) 1) {v w z : E}
    (old : ‖v‖ ≤ 1-1/R) (diff : ‖w-u • v‖ ≤ (1-u)/4+1/(4*R))
    (perturb : ‖z-w‖ ≤ 1/(4*R)) :
    ‖z‖ ≤ 1-1/(2*R) := by
  have p : 0 < R := by linarith
  have a : 1/R ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hr
  have b := norm_le_norm_sub_add w (u • v)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hu.1] at b
  rw [show 1/(2*R) = (1/R)/2 by ring]
  rw [show 1/(4*R) = (1/R)/4 by ring] at diff perturb
  linarith [norm_le_norm_sub_add z w,mul_le_mul_of_nonneg_left old hu.1,
    mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hu.2),hu.2]

theorem uniform_margin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v w z : E,
      ‖v‖ ≤ 1-1/R →
      ‖w-u • v‖ ≤ C*(R^(-(1:ℝ)/2)*(1-u)^((7:ℝ)/8) + R^(-(7:ℝ)/4)) →
      ‖z-w‖ ≤ 1/(4*R) → ‖z‖ ≤ 1-1/(2*R) := by
  filter_upwards [remainder C,eventually_ge_atTop 2] with R h r u a v w z g t f
  exact margin r a g (t.trans (h _ (sub_nonneg.mpr a.2))) f




open scoped ENNReal
open LJ
/-- Explicit mass of the independent perturbation box including the
unordered factorial. No regularity of the integrand off this box. -/
theorem perturbed_mass {k : ℕ} (x : Fin k → Plane) {r : ℝ} (hr : 0 < r)
    {W : (Fin k → Plane) → ℝ≥0∞} {T : ℝ}
    (bound : ∀ y, (∀ i, dist (y i) (x i) < r) → ENNReal.ofReal (exp (-T)) ≤ W y) :
    ENNReal.ofReal (exp (-(T+log (k.factorial:ℝ)-k*(log π+2*log r)))) ≤
      (k.factorial:ℝ≥0∞)⁻¹ * ∫⁻ y, W y := by
  let U := Set.univ.pi fun i => Metric.ball (x i) r
  have m : MeasurableSet U := MeasurableSet.univ_pi (fun _ => measurableSet_ball)
  have a : (∫⁻ _y in U, ENNReal.ofReal (exp (-T))) ≤ ∫⁻ y, W y := by
    apply le_trans _ (setLIntegral_le_lintegral U W)
    exact setLIntegral_mono' m fun y hy => bound y (fun i => hy i (Set.mem_univ _))
  apply le_trans _ (mul_le_mul_right a _)
  have v : volume U = (ENNReal.ofReal r ^ 2 * ENNReal.ofReal π)^k := by
    simp [U,volume_pi_pi,EuclideanSpace.volume_ball_fin_two]
  have fp : 0 < (k.factorial:ℝ) := by positivity
  rw [setLIntegral_const,v]
  have e : exp (-(T+log (k.factorial:ℝ)-k*(log π+2*log r))) =
      (k.factorial:ℝ)⁻¹*(exp (-T)*(r^2*π)^k) := by
    have b : 2*log r = log (r^2) := by rw [Real.log_pow]; norm_num
    rw [neg_sub,sub_eq_add_neg,neg_add,exp_add,exp_nat_mul,exp_add,exp_log Real.pi_pos,
      exp_add,exp_neg (log _),exp_log fp,b]
    rw [exp_log (by positivity)]
    ring
  rw [e,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos fp,
    ENNReal.ofReal_natCast,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow hr.le]

end SunHu.Refill

