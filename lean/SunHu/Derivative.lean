import SunHu.Intensity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian

/-! Jacobian of a smooth piece of the cutoff map. -/
open LJ LJ.Local MeasureTheory Filter Topology Real Metric
noncomputable section
namespace SunHu.Cutoff

theorem rank_one (L : Plane →L[ℝ] ℝ) (v : Plane) :
    LinearMap.det (ContinuousLinearMap.id ℝ Plane + L.smulRight v).toLinearMap =
      1 + L v := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have h := congrArg L (e.sum_repr v)
  simp only [e,Fin.sum_univ_two,map_add,map_smul,smul_eq_mul,
    EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] at h
  rw [←LinearMap.det_toMatrix e.toBasis,Matrix.det_fin_two,←h]
  simp [LinearMap.toMatrix_apply,e]
  ring

variable {r : ℝ} {n : ℕ} {x : Plane}
theorem cut_deriv (hr : 0 < r) (hn : 0 < n)
    (a : ‖x‖ ≠ r) (b : ‖x‖ ≠ radius r n) :
    ∃ L : Plane →L[ℝ] ℝ, HasFDerivAt (cut r n) L x ∧ ∀ v, L v = slope r n v x := by
  rcases lt_or_gt_of_ne a with lo|hi
  · refine ⟨0, (hasFDerivAt_const 1 x).congr_of_eventuallyEq ?_,fun v => ?_⟩
    · filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds lo)] with y hy
      exact inner hr hn hy.le
    · simp [slope,lo.not_gt]
  rcases lt_or_gt_of_ne b with lo|out
  · have px := hr.trans hi
    have z := ((hasFDerivAt_id (𝕜:=ℝ) x).norm_sq.log
      (by simpa using (sq_pos_of_pos px).ne'))
    have d := (z.const_sub (2*log (radius r n))).const_smul ((2*den n)⁻¹)
    refine ⟨_,d.congr_of_eventuallyEq ?_,fun v => ?_⟩
    · filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hi),
        continuous_norm.continuousAt.eventually (gt_mem_nhds lo)] with y f g
      have t : 0 < log (radius r n)-log ‖y‖ :=
        sub_pos.mpr (log_lt_log (hr.trans f) g)
      rw [cut,max_eq_left f.le,max_eq_left (div_pos t (dp hn)).le]
      simp only [Pi.smul_apply,smul_eq_mul,id_eq,log_pow,Nat.cast_ofNat]
      have := dp hn
      field_simp
    · simp [slope,hi,lo]
      have := dp hn
      field_simp
  · refine ⟨0,(hasFDerivAt_const 0 x).congr_of_eventuallyEq ?_,fun v => ?_⟩
    · filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds out)] with y hy
      exact outer hr hn hy.le
    · simp [slope,out.not_gt]

theorem move_deriv (hr : 0 < r) (hn : 0 < n) (v : Plane)
    (a : ‖x‖ ≠ r) (b : ‖x‖ ≠ radius r n) :
    HasFDerivAt (move r n v) (fderiv ℝ (move r n v) x) x ∧
      LinearMap.det (fderiv ℝ (move r n v) x).toLinearMap = 1 + slope r n v x := by
  obtain ⟨L,h,e⟩ := cut_deriv hr hn a b
  have j : HasFDerivAt (move r n v)
      (ContinuousLinearMap.id ℝ Plane + L.smulRight v) x :=
    (hasFDerivAt_id (𝕜:=ℝ) x).add (h.smul_const v)
  rw [j.fderiv]
  exact ⟨j,(rank_one L v).trans (by rw [e])⟩

end SunHu.Cutoff

