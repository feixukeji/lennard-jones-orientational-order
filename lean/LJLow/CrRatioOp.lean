import LJLow.CrRoots
import Mathlib.Analysis.Fourier.Convolution

/-! # Lemma 11.4. Convolution on signed sums of translates -/

open MeasureTheory Set Filter Topology
open scoped ContDiff Real FourierTransform SchwartzMap Convolution
namespace LJ.Low.Index
open LJ

noncomputable abbrev conv := SchwartzMap.convolution
  (E := Plane) (ContinuousLinearMap.mul ℂ ℂ)

lemma conv_apply (ψ g : 𝓢(Plane, ℂ)) (x : Plane) :
    conv ψ g x = ∫ z, ψ z * g (x - z) :=
  SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) _ _ _

lemma sq_int (g : 𝓢(Plane, ℂ)) : Integrable (fun x => ‖g x‖ ^ 2) := by
  exact (g.memLp 2).norm.integrable_sq

lemma conv_l2 {ψ : 𝓢(Plane, ℂ)} (h : ∀ t, ‖𝓕 ψ t‖ ≤ 2) (g : 𝓢(Plane, ℂ)) :
    (∫ x, ‖conv ψ g x‖ ^ 2) ≤ 4 * ∫ x, ‖g x‖ ^ 2 := by
  rw [← SchwartzMap.integral_norm_sq_fourier g, ← SchwartzMap.integral_norm_sq_fourier (conv ψ g),
    ← integral_const_mul]
  refine integral_mono (sq_int _) ((sq_int _).const_mul _) (fun t => ?_)
  rw [conv, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply,
    ContinuousLinearMap.mul_apply',norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith [h t,norm_nonneg (𝓕 ψ t)]) (sq_nonneg _)

theorem ratio_operator {K : Ker} {G : ℕ → Ker} (H : K.RootSequence G) {i j : ℕ}
    (hij : i < j) : ∃ ψ : 𝓢(Plane, ℂ), (∀ t, ‖𝓕 ψ t‖ ≤ 2) ∧
    ∀ {ι : Type*} [Fintype ι] (a : ι → ℝ) (y : ι → Plane), ∃ g : 𝓢(Plane, ℂ),
      (∀ x, g x = ((∑ p, a p * (G j).F (x - y p) : ℝ) : ℂ)) ∧
      (∀ x, conv ψ g x = ((∑ p, a p * (G i).F (x - y p) : ℝ) : ℂ)) := by
  obtain ⟨f,hf,hc,hr⟩ := H.ratio hij
  have h1 : ContDiff ℝ ∞ fun t => (f t : ℂ) := Complex.ofRealCLM.contDiff.comp hf
  have h2 : HasCompactSupport fun t => (f t : ℂ) :=
    hc.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  let ψ := 𝓕⁻ (h2.toSchwartzMap h1)
  have hp : ∀ t, 𝓕 ψ t = (f t : ℂ) := fun t => by dsimp [ψ]; rw [FourierTransform.fourier_fourierInv_eq]; rfl
  refine ⟨ψ,fun t => ?_,?_⟩
  · rw [hp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hr t).1.1]
    exact (hr t).1.2
  obtain ⟨⟨g,hg⟩,hg'⟩ := H.schwartz j
  obtain ⟨⟨q,hq⟩,hq'⟩ := H.schwartz i
  have he : conv ψ g = q := by
    apply (FourierTransform.fourierEquiv ℂ 𝓢(Plane, ℂ)).injective
    change 𝓕 (conv ψ g) = 𝓕 q
    ext t : 1
    rw [conv, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply,
      ContinuousLinearMap.mul_apply',hp,SchwartzMap.fourier_coe g,SchwartzMap.fourier_coe q,
      show ⇑g = _ from funext hg, show ⇑q = _ from funext hq,hg',hq',(hr t).2,Complex.ofReal_mul]
  intro ι _ a y
  refine ⟨∑ p, (a p : ℂ) • g.compSubConstCLM ℂ (y p),fun x => ?_,fun x => ?_⟩
  · simp only [sum_apply, smul_apply, SchwartzMap.compSubConstCLM_apply,
      smul_eq_mul,hg,Complex.ofReal_sum,Complex.ofReal_mul]
  · rw [map_sum,sum_apply,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul,smul_apply,smul_eq_mul,Complex.ofReal_mul,← hq,← he,
      conv_apply,conv_apply]
    simp only [SchwartzMap.compSubConstCLM_apply, sub_right_comm x (y p)]

end LJ.Low.Index
