import LJLow.CrNested

/-! # Lemma 3.1. Fourier inversion, convergence, support and smooth quotients -/

open MeasureTheory Set Filter Topology
open scoped ContDiff Real FourierTransform SchwartzMap
namespace LJ.Low
open LJ
open OAI.SharpPlanar (Node b)

namespace Ker.RootSequence

variable {K : Ker} {G : ℕ → Ker} (H : K.RootSequence G)
include H

theorem convergence {ξ : Plane} (hξ : ξ ≠ 0) :
    Tendsto (fun j => (G j).k ξ ^ 2) atTop (𝓝 (K.k ξ)) := by
  have h0 := (Ker.accuracy_zero.mul_const (K.envelope ξ)).div_const (‖ξ‖ ^ 2)
  rw [zero_mul,zero_div] at h0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h0
  rw [Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ((H.minor j).le ξ)),
    le_div_iff₀ (pow_pos (norm_pos_iff.mpr hξ) 2)]
  exact (H.minor j).error ξ

theorem positive_union : (⋃ j, {ξ | 0 < (G j).k ξ}) = {ξ | ξ ≠ 0 ∧ 0 < K.k ξ} := by
  ext ξ
  rw [mem_iUnion]
  constructor
  · rintro ⟨j,hj⟩
    exact (H.minor j).supp (subset_tsupport _ (show (G j).k ξ ≠ 0 from ne_of_gt hj))
  · rintro ⟨hξ,hk⟩
    obtain ⟨j,hj⟩ := ((H.convergence hξ).eventually_const_lt hk).exists
    exact ⟨j,lt_of_le_of_ne ((H.minor j).nonneg ξ) (fun h => by rw [← h] at hj; norm_num at hj)⟩

theorem inclusion {i j : ℕ} (hij : i < j) :
    tsupport (G i).k ⊆ {ξ | 0 < (G j).k ξ} := by
  intro ξ hξ
  have hk := ((H.minor i).supp hξ).2
  have h := H.nested i j hij ξ hξ
  exact lt_of_le_of_ne ((H.minor j).nonneg ξ) (fun he => by rw [← he] at h; nlinarith)

theorem schwartz (j : ℕ) :
    (∃ f : 𝓢(Plane,ℂ), ∀ x, f x = ((G j).F x : ℂ)) ∧
    ∀ ξ, 𝓕 (fun x => ((G j).F x : ℂ)) ξ = ((G j).k ξ : ℂ) := by
  have h := H.minor j
  have h1 : ContDiff ℝ ∞ fun ξ => ((G j).k ξ : ℂ) := Complex.ofRealCLM.contDiff.comp h.smooth
  have h2 : HasCompactSupport fun ξ => ((G j).k ξ : ℂ) :=
    h.compact.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  refine ⟨⟨𝓕 (h2.toSchwartzMap h1),fun x => ?_⟩,(G j).fourier_F h.rapid.integrable⟩
  rw [SchwartzMap.fourier_coe, ← (G j).F_fourier]; rfl

/-- The ratio used for comparing indices in Section 11.3. The value is
zero where the denominator vanishes. The bound two suffices here. -/
theorem ratio {i j : ℕ} (hij : i < j) :
    ∃ f : Plane → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ∀ ξ, f ξ ∈ Icc (0 : ℝ) 2 ∧ (G i).k ξ = f ξ * (G j).k ξ := by
  let f := (G i).k / (G j).k
  have hzero : ∀ z ∉ tsupport (G i).k, f =ᶠ[𝓝 z] fun _ => 0 := by
    intro z hz
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
    change (G i).k y = 0 at hy
    simp [f,hy]
  refine ⟨f,contDiff_iff_contDiffAt.mpr (fun z => ?_), (H.minor i).compact.mono' ?_, fun z => ?_⟩
  · by_cases hz : z ∈ tsupport (G i).k
    · have hj : 0 < (G j).k z := H.inclusion hij hz
      exact (H.minor i).smooth.contDiffAt.div (H.minor j).smooth.contDiffAt hj.ne'
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero z hz)
  · intro z h
    exact by_contra fun hz => h (hzero z hz).eq_of_nhds
  · by_cases hz : z ∈ tsupport (G i).k
    · have hj : 0 < (G j).k z := H.inclusion hij hz
      have hi := (H.minor i).nonneg z
      refine ⟨⟨div_nonneg hi hj.le, (div_le_iff₀ hj).mpr ?_⟩, (div_mul_cancel₀ _ hj.ne').symm⟩
      exact le_of_sq_le_sq (by nlinarith [H.nested i j hij z hz,(H.minor i).le z]) (by positivity)
    · rw [(hzero z hz).eq_of_nhds,image_eq_zero_of_notMem_tsupport hz]
      norm_num

end Ker.RootSequence

theorem fourier_roots {m n ℓ : ℝ} (S : SPair m n ℓ) (hl : 0 < ℓ) :
    ∃ G : ℕ → Ker, S.K.RootSequence G ∧
      (∀ j ξ, (∃ p : Node, ℓ ^ 2 * b ^ 2 * ‖ξ‖ ^ 2 = p.val) → (G j).k ξ = 0) ∧
      (∀ j z, HasSum (fun p : Site => (G j).F (z - triPoint ℓ p)) 0) ∧
      (∀ ξ ≠ 0, Tendsto (fun j => (G j).k ξ ^ 2) atTop (𝓝 (S.K.k ξ))) ∧
      (⋃ j, {ξ | 0 < (G j).k ξ}) = {ξ | ξ ≠ 0 ∧ 0 < S.K.k ξ} := by
  obtain ⟨G,h⟩ := Ker.root_sequence S.kpos
  have h0 : ∀ j ξ, (∃ p : Node, ℓ ^ 2 * b ^ 2 * ‖ξ‖ ^ 2 = p.val) → (G j).k ξ = 0 := by
    intro j ξ hξ
    have hu := (h.minor j).le ξ
    rw [S.dual ξ hξ] at hu
    nlinarith
  refine ⟨G,h,h0,fun j z => ?_,fun _ hξ => h.convergence hξ,h.positive_union⟩
  obtain ⟨C,hC,hF⟩ := (h.minor j).rapid 3
  have hp := (G j).poisson hl (r := 3) (D := C) (by norm_num)
    (fun x => by have he := (hF x).1; norm_num at he; exact he) (h0 j) z
  rwa [(h.minor j).zero,mul_zero] at hp

end LJ.Low
