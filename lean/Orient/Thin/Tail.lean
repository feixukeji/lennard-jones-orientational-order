import Orient.Thin.Collision
import Orient.Thin.Integrate

/-! Smooth image tails. Each truncated inverse power is homogeneous
outside the cutoff. Scaling to the unit sphere bounds all its derivatives. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped ContDiff ENNReal
namespace Orient.Thin

def cutPower (a : ℝ) (x : Plane) :=
  Real.smoothTransition (4*‖x‖-1) * ‖x‖ ^ (-a)

lemma cutPower_eq (a : ℝ) {x : Plane} (hx : 1/2 ≤ ‖x‖) : cutPower a x = ‖x‖ ^ (-a) := by
  rw [cutPower,Real.smoothTransition.one_of_one_le (by linarith),one_mul]

lemma cutPower_smooth (a : ℝ) : ContDiff ℝ ∞ (cutPower a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Plane) (by norm_num : (0 : ℝ) < 1/4)] with y hy
    rw [Metric.mem_ball,dist_zero_right] at hy
    rw [cutPower,Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul]
  have hn : ContDiffAt ℝ ∞ (fun x : Plane => ‖x‖) x := contDiffAt_id.norm ℝ hx
  exact (Real.smoothTransition.contDiffAt.comp x
    ((contDiffAt_const.mul hn).sub contDiffAt_const)).mul
    (hn.rpow contDiffAt_const (norm_ne_zero_iff.mpr hx))

lemma cutPower_scale (a : ℝ) {x : Plane} (hx : 1 ≤ ‖x‖) :
    cutPower a =ᶠ[𝓝 x] fun z => ‖x‖ ^ (-a) • cutPower a (‖x‖⁻¹ • z) := by
  have h : 0 < ‖x‖ := zero_lt_one.trans_le hx
  have h1 : ‖x‖/2 < ‖x‖ := by linarith
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h1)] with z hz
  have he : ‖‖x‖⁻¹ • z‖ = ‖x‖⁻¹ * ‖z‖ := by rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have hz' : 1/2 ≤ ‖‖x‖⁻¹ • z‖ := by rw [he,← div_eq_inv_mul,le_div_iff₀ h]; linarith
  rw [cutPower_eq a (by linarith : 1/2 ≤ ‖z‖),cutPower_eq a hz',smul_eq_mul,he,
    ← Real.mul_rpow h.le (by positivity),← mul_assoc,mul_inv_cancel₀ h.ne',one_mul]

lemma cutPower_bound {a : ℝ} (ha : 0 < a) (j : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ x, ‖iteratedFDeriv ℝ j (cutPower a) x‖ ≤ C * kd a x := by
  have hf : ContDiff ℝ j (cutPower a) := (cutPower_smooth a).of_le (by simp)
  have hc := hf.continuous_iteratedFDeriv (m := j) le_rfl
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Plane) 1).exists_bound_of_continuousOn hc.continuousOn
  let D := max B 1
  have hd : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨D * 2 ^ a,by positivity,fun x => ?_⟩
  have h2 : 0 < (2 : ℝ)^a := by positivity
  rcases le_or_gt ‖x‖ 1 with hx|hx
  · have h := kd_le_of ha.le (by norm_num : (0 : ℝ) < 2) (u := 0) (v := x)
      (by rw [norm_zero]; linarith)
    rw [kd_zero] at h
    rw [mul_assoc]
    exact (hB x (mem_closedBall_zero_iff.mpr hx)).trans
      ((le_max_left _ _).trans (le_mul_of_one_le_right hd.le h))
  have h0 : 0 < ‖x‖ := zero_lt_one.trans hx
  have hv : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ h0.ne']
  have hL : ContDiffAt ℝ j (fun z : Plane => ‖x‖⁻¹ • z) x := by fun_prop
  have h3 : ContDiffAt ℝ j (fun z : Plane => cutPower a (‖x‖⁻¹ • z)) x :=
    hf.contDiffAt.comp x hL
  rw [((cutPower_scale a hx.le).iteratedFDeriv ℝ j).eq_of_nhds,
    iteratedFDeriv_const_smul_apply' h3,iteratedFDeriv_comp_const_smul _ hf]
  simp only [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ (-a)),
    Real.norm_of_nonneg (by positivity : 0 ≤ (‖x‖⁻¹)^j)]
  have h4 : ‖x‖ ^ (-a) ≤ 2^a * kd a x := by
    have h5 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1+‖x‖)
      (by linarith : 1+‖x‖ ≤ 2*‖x‖) (neg_nonpos.mpr ha.le)
    rw [Real.mul_rpow (by norm_num) h0.le,Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h5
    exact (inv_mul_le_iff₀ h2).mp h5
  have h6 : (‖x‖⁻¹)^j ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hx.le)
  rw [mul_assoc D,mul_comm D]
  exact mul_le_mul h4 ((mul_le_of_le_one_left (norm_nonneg _) h6).trans
    ((hB _ (mem_closedBall_zero_iff.mpr hv.le)).trans (le_max_left _ _)))
    (by positivity) (mul_nonneg h2.le (kd_pos _ _).le)

variable {p : Period} {a : ℝ}

lemma shift_summable (hp : 4 < p.L) (ha : 2 < a) :
    Summable fun v => kd a (p.shift v) := by
  have hz : (0 : Plane) ∈ p.domain :=
    ⟨0,⟨le_rfl,zero_lt_one⟩,0,⟨le_rfl,zero_lt_one⟩,by simp⟩
  have h := p.lift_nb hp (sg 0) ha 0
  have h0 : p.base (sg 0) = sg 0 := by
    apply Config.ext'
    exact inter_eq_left.mpr (by rw [sg_carrier]; exact singleton_subset_iff.mpr hz)
  unfold Exp.nb at h
  rw [p.integral_lift,h0,sg,lintegral_cf (fun _ _ _ => Subsingleton.elim _ _)] at h
  simp only [Fin.sum_univ_one,zero_add,zero_sub,kd_neg] at h
  exact (ENNReal.summable_toReal h).congr fun _ => ENNReal.toReal_ofReal (kd_pos _ _).le

lemma shifted_bound (hp : 4 < p.L) (ha : 2 < a) (j : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ B : ℤ × ℤ → ℝ, Summable B ∧ ∀ v, ∀ x ∈ Metric.ball (0 : Plane) R,
      ‖iteratedFDeriv ℝ j (fun z => cutPower a (z+p.shift v)) x‖ ≤ B v := by
  obtain ⟨C,hC,h⟩ := cutPower_bound (by linarith : 0 < a) j
  refine ⟨fun v => C * ((1+R)^a * kd a (p.shift v)),
    ((shift_summable hp ha).mul_left _).mul_left _,fun v x hx => ?_⟩
  rw [Metric.mem_ball,dist_zero_right] at hx
  rw [iteratedFDeriv_comp_add_right]
  refine (h _).trans (mul_le_mul_of_nonneg_left (kd_le_of (by linarith : 0 ≤ a)
    (by positivity) ?_) hC.le)
  have h1 := norm_sub_le (x+p.shift v) x
  rw [add_sub_cancel_left] at h1
  nlinarith [norm_nonneg (x+p.shift v)]

def powerSum (a : ℝ) (p : Period) (x : Plane) := ∑' v, cutPower a (x + p.shift v)

lemma cut_summable (hp : 4 < p.L) (ha : 2 < a) (x : Plane) :
    Summable fun v => cutPower a (x + p.shift v) := by
  obtain ⟨B,hB,h⟩ := shifted_bound hp ha 0 (show 0 < ‖x‖+1 by positivity)
  exact Summable.of_norm_bounded hB fun v => by
    simpa using h v x (by rw [Metric.mem_ball,dist_zero_right]; linarith)

lemma powerSum_smooth (hp : 4 < p.L) (ha : 2 < a) :
    ContDiff ℝ ∞ (powerSum a p) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have h := smooth_tsum_on (s := Metric.ball (0 : Plane) (‖x‖+1))
    (g := fun v z => cutPower a (z+p.shift v)) Metric.isOpen_ball
    (fun _ => ((cutPower_smooth a).comp (contDiff_id.add contDiff_const)).contDiffOn)
    (fun j => shifted_bound hp ha j (by positivity))
  exact h.contDiffAt (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball,dist_zero_right]; linarith))

end Orient.Thin
