import Order.PairJets
import Orient.Swap.Images
import Orient.Rec.Period

noncomputable section
open LJ LJ.Local LJ.Exp Filter Set Topology
open scoped Classical ContDiff
namespace Orient.Evo.Gas
open Thin

-- Smooth the singularity strictly inside the excluded disc. At the origin
-- the central self term is zero, while every other image is unchanged.
structure Kernel (w : Window) (η : ℝ) where
  f : Plane → ℝ
  smooth : ContDiff ℝ ∞ f
  zero : f 0 = 0
  exact' : ∀ z, η ≤ ‖z‖ → f z = Gen.V w.m w.n ‖z‖
  bound : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ C * kd 6 z

variable {η : ℝ} {w : Window}

private lemma power_bound {a : ℝ} (ha : 6 ≤ a) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, ‖iteratedFDeriv ℝ j (cutPower a) z‖ ≤ C * kd 6 z := by
  obtain ⟨C,hC,b⟩ := cutPower_bound (by linarith : 0 < a) j
  exact ⟨C,hC,fun z => (b z).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg _))
      (neg_le_neg ha)) hC.le)⟩

private lemma cut_bound (w : Window) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, ‖iteratedFDeriv ℝ j (cutV w.m w.n) z‖ ≤ C * kd 6 z := by
  obtain ⟨A,hA,a⟩ := power_bound (w.hn.trans w.hm.le) j
  obtain ⟨B,hB,b⟩ := power_bound w.hn j
  have hn : 0 < w.n := by linarith [w.hn]
  have hm := hn.trans w.hm
  have hd := sub_pos.mpr w.hm
  refine ⟨(w.m-w.n)⁻¹*(w.n*A+w.m*B),by positivity,fun z => ?_⟩
  have m : ContDiff ℝ j (cutPower w.m) := (cutPower_smooth _).of_le (by simp)
  have n : ContDiff ℝ j (cutPower w.n) := (cutPower_smooth _).of_le (by simp)
  have u : ContDiff ℝ j (w.n • cutPower w.m) := m.const_smul w.n
  have v : ContDiff ℝ j (w.m • cutPower w.n) := n.const_smul w.m
  have uv : ContDiff ℝ j (w.n • cutPower w.m - w.m • cutPower w.n) := u.sub v
  have eq : cutV w.m w.n = (w.m-w.n)⁻¹ • (w.n • cutPower w.m - w.m • cutPower w.n) :=
    funext fun _ => div_eq_inv_mul _ _
  rw [eq,iteratedFDeriv_const_smul_apply uv.contDiffAt,
    iteratedFDeriv_sub_apply u.contDiffAt v.contDiffAt,
    iteratedFDeriv_const_smul_apply m.contDiffAt,iteratedFDeriv_const_smul_apply n.contDiffAt,
    norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le),mul_assoc,add_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hn.le,Real.norm_of_nonneg hm.le,
    mul_assoc,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (a z) hn.le) (mul_le_mul_of_nonneg_left (b z) hm.le)

private def profile (w : Window) (η : ℝ) (z : Plane) :=
  Real.smoothTransition (2*‖z‖/η-1) * Gen.V w.m w.n ‖z‖

private lemma profile_smooth (w : Window) (hη : 0 < η) :
    ContDiff ℝ ∞ (profile w η) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases h : z = 0
  · subst z
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0:Plane) (by positivity : 0 < η/2)] with y hy
    rw [Metric.mem_ball,dist_zero_right] at hy
    rw [profile,Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((div_le_iff₀ hη).mpr (by linarith))),zero_mul]
  have n : ContDiffAt ℝ ∞ (fun y : Plane => ‖y‖) z := contDiffAt_id.norm ℝ h
  have p (a : ℝ) : ContDiffAt ℝ ∞ (fun y : Plane => ‖y‖ ^ a) z :=
    n.rpow contDiffAt_const (norm_ne_zero_iff.mpr h)
  exact (Real.smoothTransition.contDiffAt.comp z
    (((contDiffAt_const.mul n).div_const _).sub contDiffAt_const)).mul
    (((contDiffAt_const.mul (p _)).sub (contDiffAt_const.mul (p _))).div_const _)

private lemma profile_eq (w : Window) (hη : 0 < η) (z : Plane) (hz : η ≤ ‖z‖) :
    profile w η z = Gen.V w.m w.n ‖z‖ := by
  rw [profile,Real.smoothTransition.one_of_one_le (by
    have := (le_div_iff₀ hη).mpr (by linarith : 2*η ≤ 2*‖z‖)
    linarith),one_mul]

theorem kernel (w : Window) (hη : 0 < η) : Nonempty (Kernel w η) := by
  have sm := profile_smooth w hη
  refine ⟨profile w η,sm,by simp [profile,Swap.V_zero],profile_eq w hη,fun j => ?_⟩
  obtain ⟨C,hC,tail⟩ := cut_bound w j
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Plane) (1+η)).exists_bound_of_continuousOn
    (sm.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
  refine ⟨max C (|B| * (2+η)^6),lt_max_of_lt_left hC,fun z => ?_⟩
  rcases le_or_gt ‖z‖ (1+η) with small|big
  · refine ((hB z (mem_closedBall_zero_iff.mpr small)).trans (le_abs_self _)).trans ?_
    rw [kd_six,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith : 1+‖z‖ ≤ 2+η) 6) (abs_nonneg _)) (le_max_right _ _)
  have eq : profile w η =ᶠ[𝓝 z] cutV w.m w.n := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds big)] with y hy
    change 1+η < ‖y‖ at hy
    rw [profile_eq w hη y (by linarith),cutV_eq _ _ (by linarith)]
  rw [(eq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact (tail z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (kd_pos _ _).le)

lemma Kernel.uniform (K : Kernel w η) :
    ∃ C : ℝ, 0 < C ∧ ∀ j ≤ 8, ∀ z, ‖iteratedFDeriv ℝ j K.f z‖ ≤ C * kd 6 z := by
  choose c p b using K.bound
  obtain ⟨C,hC⟩ := ((Set.finite_Iic 8).image c).bddAbove
  exact ⟨max 1 C,by positivity,fun j hj z => (b j z).trans (mul_le_mul_of_nonneg_right
    ((hC ⟨j,hj,rfl⟩).trans (le_max_right _ _)) (kd_pos _ _).le)⟩

end Orient.Evo.Gas
