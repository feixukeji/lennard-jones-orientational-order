import Orient.Rigid.Depth
import Orient.Rigid.Plane
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.Jacobian

/-! Estimate the integral after the inward displacement by its Jacobian.
Only differentiability almost everywhere of the gauge is used. -/
open LJ LJ.Local MeasureTheory Metric Set Filter
open scoped Topology
noncomputable section
namespace Orient.Rigid

private lemma det_plane (A : Plane →L[ℝ] Plane) :
    A.det = (A E) 0 * (A J) 1 - (A J) 0 * (A E) 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have he : b 0 = E := by
    apply plane_ext <;> simp [b,EuclideanSpace.basisFun_apply,E]
  have hj : b 1 = J := by
    apply plane_ext <;> simp [b,EuclideanSpace.basisFun_apply,J]
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix b,Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply,he,hj]
  rfl

private lemma det_radial {t : Plane → ℝ} {x : Plane} (ht : DifferentiableAt ℝ t x) :
    (fderiv ℝ (fun y => t y • y) x).det = t x * (t x + fderiv ℝ t x x) := by
  have eq : x 0 • E + x 1 • J = x := by apply plane_ext <;> simp [E,J]
  have hd : x 0 * fderiv ℝ t x E + x 1 * fderiv ℝ t x J = fderiv ℝ t x x := by
    simpa only [map_add,map_smul,smul_eq_mul] using congrArg (fderiv ℝ t x) eq
  rw [fderiv_fun_smul ht (f := fun y => y) (differentiableAt_id (x := x)),det_plane,← hd]
  simp [E,J]; ring

variable {D : Set Plane} {x : Plane}

private lemma radial_derivative (hd : DifferentiableAt ℝ (factor D) x) :
    fderiv ℝ (factor D) x x = 16 * gauge D x := by
  have hc : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const x
  have hf : HasFDerivAt (factor D) (fderiv ℝ (factor D) x) ((1:ℝ) • x) := by
    rw [one_smul]; exact hd.hasFDerivAt
  have he : (factor D ∘ (fun t : ℝ => t • x)) =ᶠ[𝓝 1] fun t => 16 * gauge D x * t - 15 := by
    filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with t ht
    simp only [Function.comp_apply,factor,depth,gauge_smul_of_nonneg ht.le,smul_eq_mul]
    ring
  have h := (hf.comp_hasDerivAt (1:ℝ) hc).congr_of_eventuallyEq he.symm
  exact h.unique (by simpa using (((hasDerivAt_id' (1:ℝ)).const_mul (16*gauge D x)).sub_const 15))

private lemma expands (h : Body D) (hx : x ∈ outer D) (hd : DifferentiableAt ℝ (factor D) x) :
    4 ≤ |(fderiv ℝ (inward D) x).det| := by
  unfold inward
  rw [det_radial hd,radial_derivative hd]
  have a := (h.outer_factor hx).1
  have b : 1-gauge D x ≤ 1/32 := hx.2
  exact (show 4 ≤ factor D x * (factor D x + 16*gauge D x) by nlinarith).trans (le_abs_self _)

lemma Body.expansion (h : Body D) {g : Plane → ℝ} (hc : ContinuousOn g D)
    (hg : IntegrableOn g D) (hp : ∀ x, 0 ≤ g x) :
    IntegrableOn (g ∘ inward D) (outer D) ∧
      4 * (∫ x in outer D, g (inward D x)) ≤ ∫ x in D, g x := by
  let S := outer D ∩ {x | DifferentiableAt ℝ (factor D) x}
  have ms : MeasurableSet S := h.outer_meas.inter (measurableSet_of_differentiableAt _ _)
  have ss : S ⊆ outer D := inter_subset_left
  have eq : volume.restrict (outer D) = volume.restrict S := by
    apply Measure.restrict_congr_set
    obtain ⟨K,hK⟩ := h.lip
    filter_upwards [hK.ae_differentiableAt (μ := volume)] with x hx
    have hf : DifferentiableAt ℝ (factor D) x :=
      (differentiableAt_const _).sub ((differentiableAt_const _).mul hx)
    simp [S,hf]
  have der (x : Plane) (hx : x ∈ S) :
      HasFDerivWithinAt (inward D) (fderiv ℝ (inward D) x) S x := by
    have t : DifferentiableAt ℝ (factor D) x := hx.2
    exact (t.smul differentiableAt_id).hasFDerivAt.hasFDerivWithinAt
  have inj := h.inward_inj.mono ss
  have im : inward D '' S ⊆ D := image_subset_iff.mpr fun x hx => h.inward_mem (ss hx)
  have ii := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ms der inj g).mp
    (hg.mono_set im)
  have ge : ∀ᵐ x ∂volume.restrict S, 4 * g (inward D x) ≤
      |(fderiv ℝ (inward D) x).det| • g (inward D x) := by
    filter_upwards [ae_restrict_mem ms] with x hx
    exact mul_le_mul_of_nonneg_right (expands h hx.1 hx.2) (hp _)
  have ci : Continuous (inward D) :=
    (continuous_const.sub (continuous_const.mul h.cont)).smul continuous_id
  unfold IntegrableOn
  rw [eq]
  constructor
  · apply Integrable.mono' ii
      ((hc.comp ci.continuousOn (fun _ hx => h.inward_mem (ss hx))).aestronglyMeasurable ms)
    filter_upwards [ge] with x hx
    rw [Function.comp_apply,Real.norm_of_nonneg (hp _)]
    linarith [hp (inward D x)]
  · rw [← integral_const_mul]
    apply (integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (by norm_num) (hp _))
      ii ge).trans
    rw [← integral_image_eq_integral_abs_det_fderiv_smul volume ms der inj g]
    exact setIntegral_mono_set hg (.of_forall hp) (.of_forall im)

end Orient.Rigid
