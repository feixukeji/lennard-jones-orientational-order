import Orient.Rigid.ComplexPlane
import Orient.Rigid.Projection
import Mathlib.Analysis.Calculus.ContDiff.Convolution

open LJ LJ.Local MeasureTheory Metric Set ContinuousLinearMap
open scoped Convolution RealInnerProductSpace
noncomputable section
namespace Orient.Rigid

abbrev scaleC := lsmul ℝ ℝ (E := ℂ)

variable {D : Set Plane} {H : Plane → Plane} {k : Plane → ℝ} {r : ℝ}

lemma W_integrable (hd : Bornology.IsBounded D) (ho : IsOpen D)
    (hp : MemLp H 2 (volume.restrict D)) : Integrable (D.indicator (W ∘ H)) := by
  let _ : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hd.measure_lt_top.ne
  rw [integrable_indicator_iff ho.measurableSet]
  exact W.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
    (hp.integrable (by norm_num))

private lemma weak_complex (ho : IsOpen D) (hc : WeakCR D H) {φ : Plane → ℝ}
    (hφ : Test D φ) (F : Plane → ℂ) (eq : F = D.indicator (W ∘ H)) :
    (∫ y, (fderiv ℝ φ y E) • F y + Complex.I * ((fderiv ℝ φ y J) • F y)) = 0 := by
  have ident (y : Plane) :
      (fderiv ℝ φ y E) • W (H y) + Complex.I * ((fderiv ℝ φ y J) • W (H y)) =
      (↑(⟪H y, grad φ y⟫) - ↑(⟪H y, rotJ (grad φ y)⟫) * Complex.I : ℂ) := by
    apply Complex.ext <;>
      simp [W_apply,inner_coord,rotJ_apply0,rotJ_apply1,grad,Complex.real_smul] <;> ring
  subst F
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
    (by intro y hy; simp [hy])]
  by_cases hi : Integrable (fun y => (fderiv ℝ φ y E) • D.indicator (W ∘ H) y +
      Complex.I * ((fderiv ℝ φ y J) • D.indicator (W ∘ H) y)) (volume.restrict D)
  · apply Complex.ext
    · refine (integral_re hi).symm.trans ?_
      rw [Complex.zero_re,← (hc φ hφ).1]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
      rw [indicator_of_mem hy,Function.comp_apply,ident]
      simp
    · refine (integral_im hi).symm.trans ?_
      rw [Complex.zero_im,← neg_zero,← (hc φ hφ).2,← integral_neg]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
      rw [indicator_of_mem hy,Function.comp_apply,ident]
      simp
  · rw [integral_undef hi]

private lemma translates (hk : ContDiff ℝ 2 k) (hs : tsupport k ⊆ closedBall 0 r)
    {x : Plane} (sub : closedBall x r ⊆ D) : Test D (fun y => k (x-y)) := by
  have h : tsupport (fun y => k (x-y)) ⊆ closedBall x r := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have hm := hs (subset_tsupport k (show x-y ∈ Function.support k from hy))
    rwa [mem_closedBall,dist_comm,dist_eq_norm,← mem_closedBall_zero_iff]
  exact ⟨hk.comp (contDiff_const.sub contDiff_id),
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) h, h.trans sub⟩

set_option maxHeartbeats 600000 in
lemma smooth_CR (ho : IsOpen D) (hc : WeakCR D H)
    (hF : Integrable (D.indicator (W ∘ H))) (hk : ContDiff ℝ 2 k)
    (hs : tsupport k ⊆ closedBall 0 r) :
    Hol (k ⋆[scaleC] D.indicator (W ∘ H)) {x | closedBall x r ⊆ D} := by
  let F := D.indicator (W ∘ H)
  have hs' : HasCompactSupport k :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  have hl : LocallyIntegrable F volume := hF.locallyIntegrable
  have hk' : ContDiff ℝ 1 k := hk.of_le (by norm_num)
  intro x hx
  rw [← convolution_flip]
  have hd := hs'.hasFDerivAt_convolution_right scaleC.flip hl hk' x
  have d (v : Plane) :
      fderiv ℝ (F ⋆[scaleC.flip] k) x v = ∫ y, fderiv ℝ k (x-y) v • F y := by
    rw [hd.fderiv,convolution_precompR_apply _ hl (hs'.fderiv ℝ)
      (hk'.continuous_fderiv one_ne_zero)]
    rfl
  have i (v : Plane) : Integrable (fun y => fderiv ℝ k (x-y) v • F y) :=
    (hs'.fderiv_apply ℝ v).convolutionExists_right scaleC.flip hl
      (((hk.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous) x
  have dφ (y v : Plane) :
      fderiv ℝ (fun z => k (x-z)) y v = -fderiv ℝ k (x-y) v := by
    have dd := ((hk'.differentiable one_ne_zero (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y (𝕜 := ℝ)).sub (hasFDerivAt_id y)))
    simpa [Function.comp_def] using congrArg (fun A : Plane →L[ℝ] ℝ => A v) dd.fderiv
  have hw := weak_complex ho hc (translates hk hs hx) F rfl
  simp_rw [dφ,neg_smul,mul_neg,← neg_add] at hw
  rw [integral_neg, neg_eq_zero,integral_add (i E) ((i J).const_mul Complex.I),
    integral_const_mul,← d,← d] at hw
  have he : Z.symm 1 = E := by apply Z.injective; simp [Z_apply,E]; rfl
  have hj : Z.symm Complex.I = J := by apply Z.injective; simp [Z_apply,J]; rfl
  rw [differentiableAt_complex_iff_differentiableAt_real]
  let G := (F ⋆[scaleC.flip] k)
  have hd' : DifferentiableAt ℝ G (Z.symm (Z x)) := by
    rw [LinearIsometryEquiv.symm_apply_apply]; exact hd.differentiableAt
  refine ⟨hd'.comp _ Z.symm.toContinuousLinearEquiv.differentiableAt, ?_⟩
  change fderiv ℝ (G ∘ Z.symm.toContinuousLinearEquiv) (Z x) Complex.I =
    Complex.I * fderiv ℝ (G ∘ Z.symm.toContinuousLinearEquiv) (Z x) 1
  rw [ContinuousLinearEquiv.comp_right_fderiv,comp_apply,comp_apply]
  change fderiv ℝ G (Z.symm (Z x)) (Z.symm Complex.I) =
    Complex.I * fderiv ℝ G (Z.symm (Z x)) (Z.symm 1)
  rw [hj,he,LinearIsometryEquiv.symm_apply_apply,eq_neg_of_add_eq_zero_left hw,
    mul_neg,← mul_assoc,Complex.I_mul_I]
  ring

end Orient.Rigid
