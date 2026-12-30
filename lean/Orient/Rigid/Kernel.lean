import Orient.Rigid.RadialMean

/-! Radial kernels on the Euclidean plane. An abstract Mathlib bump need
only be even, so we apply a one-dimensional bump to the squared norm. -/
open LJ LJ.Local MeasureTheory Metric Set ContinuousLinearMap
open scoped Convolution
noncomputable section
namespace Orient.Rigid

lemma radial_kernel {r : ℝ} (hr : 0 < r) :
    ∃ k : Plane → ℝ, ContDiff ℝ 2 k ∧ tsupport k ⊆ closedBall 0 r ∧
      (∀ a x, k (rotP a x) = k x) ∧ (∀ x, k (-x) = k x) ∧ (∫ x, k x) = 1 := by
  let b : ContDiffBump (0:ℝ) := ⟨r^2/2,r^2,by positivity,by linarith [sq_pos_of_pos hr]⟩
  let g (x : Plane) := b (‖x‖^2)
  have hg : ContDiff ℝ 2 g := b.contDiff.comp (contDiff_id.norm_sq ℝ)
  have hs : tsupport g ⊆ closedBall 0 r := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    have he : ‖x‖^2 ∈ Function.support b := hx
    rw [b.support_eq, mem_ball_zero_iff,Real.norm_of_nonneg (sq_nonneg _)] at he
    exact mem_closedBall_zero_iff.mpr (le_of_sq_le_sq (le_of_lt he) hr.le)
  have cs : HasCompactSupport g :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  have h₀ : g 0 = 1 := by
    simpa [g] using b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
  have hpos : 0 < ∫ x, g x := hg.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    cs (fun _ => b.nonneg) (by rw [h₀]; norm_num)
  refine ⟨fun x => (∫ y, g y)⁻¹ * g x,contDiff_const.mul hg,?_,?_,?_,?_⟩
  · apply Subset.trans _ hs
    apply closure_mono
    intro x hx
    exact right_ne_zero_of_mul hx
  · intros; simp [g]
  · intros; simp [g]
  · rw [integral_const_mul,inv_mul_cancel₀ hpos.ne']

private lemma assoc (k j : Plane → ℝ) {F : Plane → ℂ} (hk : HasCompactSupport k)
    (ck : Continuous k) (hj : HasCompactSupport j) (cj : Continuous j)
    (hF : Integrable F) (x : Plane) :
    ((k ⋆[mul ℝ ℝ] j) ⋆[lsmul ℝ ℝ] F) x =
      (k ⋆[lsmul ℝ ℝ] (j ⋆[lsmul ℝ ℝ] F)) x := by
  refine convolution_assoc _ _ _ _ (fun a b c => mul_smul a b c)
    ck.aestronglyMeasurable cj.aestronglyMeasurable hF.aestronglyMeasurable
    (.of_forall (hk.convolutionExists_left _ ck cj.locallyIntegrable))
    (.of_forall (hj.norm.convolutionExists_left _ cj.norm hF.norm.locallyIntegrable)) ?_
  exact hk.norm.convolutionExists_left _ ck.norm
    (hj.norm.continuous_convolution_left _ cj.norm hF.norm.locallyIntegrable).locallyIntegrable x

lemma swap_kernel (k j : Plane → ℝ) {F : Plane → ℂ} (hk : HasCompactSupport k)
    (ck : Continuous k) (hj : HasCompactSupport j) (cj : Continuous j)
    (hF : Integrable F) (x : Plane) :
    (k ⋆[lsmul ℝ ℝ] (j ⋆[lsmul ℝ ℝ] F)) x =
      (j ⋆[lsmul ℝ ℝ] (k ⋆[lsmul ℝ ℝ] F)) x := by
  rw [← assoc k j hk ck hj cj hF,← assoc j k hj cj hk ck hF]
  have he : (k ⋆[mul ℝ ℝ] j) = (j ⋆[mul ℝ ℝ] k) := by
    ext1 p
    rw [convolution_eq_swap, convolution_def]
    exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)
  rw [he]

end Orient.Rigid
