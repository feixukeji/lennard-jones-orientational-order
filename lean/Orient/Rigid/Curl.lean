import Orient.Rigid.Plane
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.L2Space

/-! A quarter turn of a Lipschitz gradient has zero weak divergence.
For the two directional integrations by parts use Mathlib's real version
of Rademacher's theorem, followed by symmetry of the test Hessian. -/
open LJ LJ.Local MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace Orient.Rigid

def grad (g : Plane → ℝ) (x : Plane) : Plane := !₂[fderiv ℝ g x E, fderiv ℝ g x J]

structure Test (D : Set Plane) (φ : Plane → ℝ) : Prop where
  diff : ContDiff ℝ 2 φ
  supp : HasCompactSupport φ
  inside : tsupport φ ⊆ D

variable {D : Set Plane} {φ g : Plane → ℝ} {K : ℝ≥0}

lemma Test.lip (h : Test D φ) : ∃ C, LipschitzWith C φ :=
  h.diff.lipschitzWith_of_hasCompactSupport h.supp (by norm_num)

lemma Test.differential (h : Test D φ) : ContDiff ℝ 1 (fderiv ℝ φ) :=
  h.diff.fderiv_right (by norm_num)

lemma Test.dir (h : Test D φ) (v : Plane) :
    ContDiff ℝ 1 (fun x => fderiv ℝ φ x v) :=
  h.differential.clm_apply contDiff_const

lemma Test.grad_continuous (h : Test D φ) : Continuous (grad φ) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (h.dir E).continuous
  · exact (h.dir J).continuous

lemma Test.grad_support (h : Test D φ) : HasCompactSupport (grad φ) := by
  refine IsCompact.of_isClosed_subset (h.supp.fderiv ℝ) (isClosed_tsupport _) (closure_mono ?_)
  intro x hx
  contrapose! hx
  simp only [Function.notMem_support] at hx ⊢
  apply plane_ext <;> simp [grad,hx]

lemma Test.grad_lp (h : Test D φ) : MemLp (grad φ) 2 (volume.restrict D) :=
  h.grad_continuous.memLp_of_hasCompactSupport h.grad_support

private lemma parts (hg : LipschitzWith K g) (h : Test D φ) (u v : Plane) :
    (∫ x in D, fderiv ℝ g x u * fderiv ℝ φ x v) =
    ∫ x, (-fderiv ℝ (fderiv ℝ φ) x u v) * g x := by
  have cs := h.supp.fderiv_apply ℝ v
  obtain ⟨C,hC⟩ := (h.dir v).lipschitzWith_of_hasCompactSupport cs one_ne_zero
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
    intro x hx
    have hz : fderiv ℝ φ x v = 0 := Function.notMem_support.mp fun h' =>
      hx (h.inside (tsupport_fderiv_apply_subset ℝ v (subset_tsupport _ h')))
    rw [hz,mul_zero])]
  refine Eq.trans ?_ ((hg.integral_lineDeriv_mul_eq (μ := volume) hC cs u).trans ?_)
  · apply integral_congr_ae
    filter_upwards [hg.ae_differentiableAt (μ := volume)] with x hx
    rw [hx.lineDeriv_eq_fderiv]
  · apply integral_congr_ae
    filter_upwards with x
    rw [((h.dir v).differentiable one_ne_zero x).lineDeriv_eq_fderiv,
      fderiv_clm_apply (h.differential.differentiable one_ne_zero x) (differentiableAt_const _)]
    simp

private lemma int_product (hg : LipschitzWith K g) (h : Test D φ) (u v : Plane) :
    IntegrableOn (fun x => fderiv ℝ g x u * fderiv ℝ φ x v) D := by
  have hi := (h.dir v).continuous.integrable_of_hasCompactSupport
    (μ := volume.restrict D) (h.supp.fderiv_apply ℝ v)
  have hm := measurable_fderiv_apply_const ℝ g u
  refine Integrable.mono' (hi.norm.const_mul ((K : ℝ) * ‖u‖))
    (hm.mul (h.dir v).continuous.measurable).aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (((fderiv ℝ g x).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hg) (norm_nonneg _)))
      (norm_nonneg _)

lemma grad_curl (hg : LipschitzWith K g) (h : Test D φ) :
    (∫ x in D, inner ℝ (rotJ (grad g x)) (grad φ x)) = 0 := by
  have he (x : Plane) : inner ℝ (rotJ (grad g x)) (grad φ x) =
      fderiv ℝ g x E * fderiv ℝ φ x J - fderiv ℝ g x J * fderiv ℝ φ x E := by
    simp [inner_coord,rotJ_apply0,rotJ_apply1,grad]; ring
  simp_rw [he]
  rw [integral_sub (int_product hg h E J) (int_product hg h J E),
    parts hg h, parts hg h, sub_eq_zero]
  apply integral_congr_ae
  filter_upwards with x
  have hs := (h.diff.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  rw [hs.eq E J]

end Orient.Rigid
