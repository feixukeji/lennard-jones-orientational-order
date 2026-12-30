import Orient.Rigid.ComplexPlane
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

open LJ LJ.Local Metric Set MeasureTheory Real
open scoped Convolution
noncomputable section
namespace Orient.Rigid

private lemma rot_cont : Continuous (fun p : ℝ × Plane => rotP p.1 p.2) := by
  have eq : (fun p : ℝ × Plane => rotP p.1 p.2) =
      fun p => Z.symm (circleMap 0 1 p.1 * Z p.2) := by
    ext1 p
    rw [← Z_rot,LinearIsometryEquiv.symm_apply_apply]
  rw [eq]
  unfold circleMap
  fun_prop

variable {F : Plane → ℂ} {D : Set Plane} {x : Plane} {r : ℝ}

lemma Hol.radial (h : Hol F D) (sub : closedBall x r ⊆ D)
    (k : Plane → ℝ) (hk : Continuous k) (rad : ∀ t y, k (rotP t y) = k y) :
    (∫ y in closedBall 0 r, k y • F (x+y)) = (∫ y in closedBall 0 r, k y) • F x := by
  let S := closedBall (0:Plane) r
  let g (t : ℝ) (y : Plane) := k y • F (x + rotP t y)
  have rot (t : ℝ) : (∫ y in S, g t y) = ∫ y in S, k y • F (x+y) := by
    have hs : rotP t '' S = S := by
      ext y
      rw [← (rotP t).apply_symm_apply y, (rotP t).injective.mem_set_image]
      simp [S]
    have e := (rotP t).measurePreserving.setIntegral_image_emb
      (rotP t).toHomeomorph.measurableEmbedding (fun y => k y • F (x+y)) S
    simp_rw [hs,rad] at e
    exact e.symm
  have ig : Integrable (Function.uncurry g)
      ((volume.restrict (Icc 0 (2*π))).prod (volume.restrict S)) := by
    rw [Measure.prod_restrict]
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))
    refine (hk.comp continuous_snd).continuousOn.smul (h.cont.comp
      (continuous_const.add rot_cont).continuousOn ?_)
    intro p hp
    apply sub
    change x + rotP p.1 p.2 ∈ closedBall x r
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left,LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.mp hp.2
  have e := integral_integral_swap ig
  simp_rw [rot] at e
  have hpi : 0 < 2*π := by positivity
  have circle (y : Plane) (hy : y ∈ S) :
      (∫ t in Icc 0 (2*π), g t y) = (2*π) • (k y • F x) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi.le]
    unfold g
    rw [intervalIntegral.integral_smul, h.circles sub (mem_closedBall_zero_iff.mp hy), smul_comm]
  rw [setIntegral_const, Real.volume_real_Icc_of_le hpi.le, sub_zero,
    setIntegral_congr_fun measurableSet_closedBall circle, integral_smul, integral_smul_const] at e
  exact smul_right_injective ℂ hpi.ne' e

lemma Hol.disc_mean (h : Hol F D) (sub : closedBall x r ⊆ D) :
    (∫ y in closedBall x r, F y) = volume.real (closedBall x r) • F x := by
  have hs : (fun y => x+y) '' closedBall 0 r = closedBall x r := by
    ext y
    constructor
    · rintro ⟨v,hv,rfl⟩
      simpa [mem_closedBall,dist_eq_norm] using hv
    · intro hy
      exact ⟨y-x,by simpa [mem_closedBall,dist_eq_norm] using hy,add_sub_cancel _ _⟩
  have he := (measurePreserving_add_left volume x).setIntegral_image_emb
    (Homeomorph.addLeft x).measurableEmbedding F (closedBall 0 r)
  rw [hs] at he
  rw [he]
  simpa [setIntegral_const,Measure.addHaar_real_closedBall_center] using
    h.radial sub (fun _ => 1) continuous_const (fun _ _ => rfl)

lemma Hol.kernel_mean (h : Hol F D) (sub : closedBall x r ⊆ D) (k : Plane → ℝ)
    (hc : Continuous k) (hr : ∀ t y, k (rotP t y) = k y) (hn : ∀ y, k (-y) = k y)
    (zero : ∀ y ∉ closedBall 0 r, k y = 0) (hi : (∫ y, k y) = 1) :
    (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] F) x = F x := by
  rw [convolution_def, ← integral_neg_eq_self]
  simp only [hn,sub_neg_eq_add,ContinuousLinearMap.lsmul_apply]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 r)
    (by intro y hy; rw [zero y hy,zero_smul]), h.radial sub _ hc hr,
    setIntegral_eq_integral_of_forall_compl_eq_zero zero,hi,one_smul]

end Orient.Rigid
