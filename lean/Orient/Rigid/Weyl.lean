import Orient.Rigid.Kernel
import Orient.Rigid.Smoothing

/-! A local Weyl lemma. An arbitrary small mollifier gives holomorphic
functions. Averaging these by a fixed radial kernel and commuting the two
convolutions identifies their pointwise limit locally with a smooth function. -/
open LJ LJ.Local MeasureTheory Metric Set Filter
open scoped Convolution Topology
noncomputable section
namespace Orient.Rigid

theorem representative {D : Set Plane} {H : Plane → Plane}
    (hd : Bornology.IsBounded D) (ho : IsOpen D) (hp : MemLp H 2 (volume.restrict D))
    (hc : WeakCR D H) :
    ∃ F : Plane → ℂ, Hol F D ∧ F =ᵐ[volume.restrict D] W ∘ H := by
  let f := D.indicator (W ∘ H)
  have hi : Integrable f := W_integrable hd ho hp
  let b (i : ℕ) : ContDiffBump (0:Plane) :=
    ⟨(1/(i+1:ℝ))/2,1/(i+1:ℝ),by positivity,by
      have : 0 < 1/(i+1:ℝ) := by positivity
      linarith⟩
  have h₀ : Tendsto (fun i => (b i).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let g (i : ℕ) := (b i).normed volume
  let F (x : Plane) := limUnder atTop (fun i => (g i ⋆[scaleC] f) x)
  refine ⟨F, ?_, ?_⟩
  · intro x hx
    obtain ⟨s,hs,sub⟩ := Metric.isOpen_iff.mp ho x hx
    let r := s/4
    have hr : 0 < r := by unfold r; positivity
    obtain ⟨k,hk,hsupp,hrad,hn,hnorm⟩ := radial_kernel hr
    have hks : HasCompactSupport k :=
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hsupp
    have ck : Continuous (k ⋆[scaleC] f) :=
      hks.continuous_convolution_left _ hk.continuous hi.locallyIntegrable
    have localEq : F =ᶠ[𝓝 x] (k ⋆[scaleC] f) := by
      filter_upwards [ball_mem_nhds x hr] with y hy
      have t := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) h₀ ck y
      apply Tendsto.limUnder_eq
      refine t.congr' ?_
      filter_upwards [h₀.eventually (gt_mem_nhds hr)] with i hbi
      have hgi : ContDiff ℝ 2 (g i) := (b i).contDiff_normed (n := 2)
      have hg := smooth_CR ho hc hi hgi (r := (b i).rOut)
        (by unfold g; rw [ContDiffBump.tsupport_normed_eq])
      have sub' : closedBall y r ⊆ {z | closedBall z (b i).rOut ⊆ D} := by
        intro z hz w hw
        apply sub
        rw [mem_ball] at hy ⊢
        change (b i).rOut < r at hbi
        unfold r at *
        linarith [dist_triangle4 w z y x,mem_closedBall.mp hz,mem_closedBall.mp hw]
      exact (swap_kernel (g i) k (b i).hasCompactSupport_normed hgi.continuous
        hks hk.continuous hi y).trans (hg.kernel_mean sub' k hk.continuous hrad hn
          (fun z hz => Function.notMem_support.mp fun h => hz (hsupp (subset_tsupport _ h))) hnorm)
    have hxs : closedBall x r ⊆ D := by
      exact (closedBall_subset_ball (show r < s by unfold r; linarith)).trans sub
    have hk' := smooth_CR ho hc hi hk hsupp x hxs
    exact hk'.congr_of_eventuallyEq (localEq.comp_tendsto
      (show Tendsto Z.symm (𝓝 (Z x)) (𝓝 x) by simpa using Z.symm.continuous.tendsto (Z x)))
  · have ae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable h₀
      (K := 2) (.of_forall fun i => by change 1/(i+1:ℝ) ≤ 2*(1/(i+1:ℝ)/2); linarith)
      hi.locallyIntegrable
    filter_upwards [ae_restrict_of_ae ae, ae_restrict_mem ho.measurableSet] with x he hx
    exact he.limUnder_eq.trans (indicator_of_mem hx _)

end Orient.Rigid
