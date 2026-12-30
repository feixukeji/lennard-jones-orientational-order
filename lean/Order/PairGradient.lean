import Order.DirectedPairs

noncomputable section
open LJ Real
namespace Orient.Vib.Mod
open Concrete

private lemma pair_stationary {a : Params} {l : ℝ} (m : Margin a l)
    {z : Plane} (hz : l ≤ ‖z‖) : fderiv ℝ (pair a z) 0 = 0 := by
  have nz : z ≠ 0 := norm_pos_iff.mp (by linarith [m.eta, m.gap])
  let F := profile a.w (param a.w z)
  let S : Plane →L[ℝ] Plane := (√a.β)⁻¹ • ‖z‖⁻¹ • ContinuousLinearMap.id ℝ Plane
  have center : HasFDerivAt (capped F a.pairTol) (0 : Plane →L[ℝ] ℝ) (S 0) := by
    rw [map_zero]
    have df : HasFDerivAt F (fderiv ℝ F 0) 0 :=
      ((profile_at a.w nz).differentiableAt (by norm_num)).hasFDerivAt
    have h := (df.sub_const (F 0)).sub (fderiv ℝ F 0).hasFDerivAt
    rw [sub_self] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖(0:Plane)‖ < a.pairTol by simpa using m.tol))] with y hy
    have one : cap a.pairTol ‖y‖ = 1 := fall_one (by linarith [m.tol]) hy.le
    rw [capped, one, one_mul, residual, add_sub_cancel, Pi.sub_apply]
  have eq : pair a z = fun y => a.β * (‖z‖^6)⁻¹ * capped F a.pairTol (S y) :=
    funext (pair_eq nz m.beta m.tol)
  rw [eq]
  simpa only [Function.comp_apply, ContinuousLinearMap.zero_comp, smul_zero] using
    ((center.comp 0 S.hasFDerivAt).const_mul (a.β * (‖z‖^6)⁻¹)).fderiv

theorem pair_force {a : Params} {l : ℝ} (m : Margin a l)
    {z : Plane} (hz : l ≤ ‖z‖) {B : ℝ} (hb : 0 ≤ B)
    (d : ∀ q v, |D₂ (pair a z) q v v| ≤ B*‖v‖^2)
    (q v : Plane) :
    |fderiv ℝ (pair a z) q v| ≤ B*‖q‖*‖v‖ := by
  have sm : ContDiff ℝ 2 (pair a z) := (pair_smooth m hz).of_le (by norm_num)
  have hess (w : Plane) : ‖D₂ (pair a z) w‖ ≤ B := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hb fun u hu =>
      ContinuousLinearMap.opNorm_le_of_unit_norm hb fun b hb' => ?_
    let H := D₂ (pair a z) w
    have sym : H b u = H u b := sm.contDiffAt.isSymmSndFDerivAt (by simp) b u
    have pol : H (u+b) (u+b) - H (u-b) (u-b) = 4 * H u b := by
      simp only [map_add, map_sub, add_apply, sub_apply, sym]
      ring
    have bound := (abs_sub _ _).trans (add_le_add (d w (u+b)) (d w (u-b)))
    rw [pol, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4), ← mul_add,
      parallelogram_law_with_norm ℝ, hu, hb'] at bound
    change ‖H u b‖ ≤ B
    rw [Real.norm_eq_abs]
    linarith only [bound]
  have force := (origin_bounds (x := q) (norm_nonneg q) hb
    (show pair a z 0 = 0 by simp [pair]) (pair_stationary m hz)
    (fun w _ => ⟨sm.contDiffAt, hess w⟩) le_rfl).1
  exact ((fderiv ℝ (pair a z) q).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right force (norm_nonneg _))

end Orient.Vib.Mod
