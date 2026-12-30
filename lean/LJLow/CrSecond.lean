import LJLow.CrTransport

/-! # Lemma 11.1 for the pattern field, including the second score identity -/

open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace LJ.Low
open LJ LowStatement

namespace FrozenLaw
variable {N : ℕ} {m n ℓ β : ℝ} {S : Finset Site} {F ξ : Mob N → Mob N}
    (E : FrozenLaw m n ℓ β S N)
include E
local notation "U" => (frozenEnergy m n ℓ S (ι := Fin N))
local notation "H" => (softEnergy m n ℓ S (N := N))
local notation "D" => (confs (voronoiUnion ℓ S) N)
local notation "avg" => (mean β (voronoiUnion ℓ S) U)

/-- The Hessian in the active direction is unchanged by regularisation.
Differentiate along the line twice, retaining the constant core energy. -/
lemma hessian_eq (hF : SmoothField ℓ S F) {x : Mob N} (hx : x ∈ D) (hi : Function.Injective x) :
    fieldHess U F x = fieldHess H F x := by
  have h0 : ContDiffAt ℝ ∞ U x :=
    (E.smooth.contDiffAt.add (coreEnergy_smooth m n ℓ hi)).congr_of_eventuallyEq
      (frozen_decomposition E.hn E.hm E.hl hx)
  let u := F x
  let line := fun t : ℝ => x + t • u
  have hm : ∀ t, HasDerivAt line u t := by
    intro t; simpa [line] using (((hasDerivAt_id' t).smul_const u).const_add x)
  have hz : line 0 = x := by simp [line]
  have ha : Tendsto line (𝓝 0) (𝓝 x) := hz ▸ (hm 0).continuousAt.tendsto
  have hu : ∀ i k : Fin N, ‖x i - x k‖ < 8 / 10 * ℓ → u i = u k := by
    intro i k hik
    by_cases h : i = k
    · rw [h]
    · exact (hF.pair _ _ _ h hik).trans (hF.pair _ _ _ (Ne.symm h) (by rwa [norm_sub_rev])).symm
  have he : U ∘ line =ᶠ[𝓝 0] fun t => H (line t) + coreEnergy m n ℓ x := by
    filter_upwards [ha.eventually (frozen_decomposition E.hn E.hm E.hl hx), move_small E.hl x u] with t ht hd
    exact ht.trans (congrArg (H (line t) + ·) (core_constant m n E.hl hu hd))
  have he' : (fun t => fderiv ℝ U (line t) u) =ᶠ[𝓝 0] fun t => fderiv ℝ H (line t) u := by
    have hd := (h0.of_le (m := 1) (by simp)).eventually (by simp)
    filter_upwards [he.eventually_nhds, ha.eventually hd] with t ht hdt
    have h1 := ((hdt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hm t))
    have h2 := ((E.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hm t))
    exact h1.unique ((h2.add_const _).congr_of_eventuallyEq ht)
  have hq : ∀ g : Mob N → ℝ, ContDiffAt ℝ ∞ g x →
      HasDerivAt (fun t => fderiv ℝ g (line t) u) (fieldHess g F x) 0 := by
    intro g hg
    have hg1 : ContDiffAt ℝ 1 (fderiv ℝ g) x := hg.fderiv_right (by simp)
    have h3 : HasDerivAt line u 0 := hm _
    have h4 : DifferentiableAt ℝ (fderiv ℝ g) (line 0) := by rw [hz]; exact hg1.differentiableAt (by simp)
    have h5 := (h4.hasFDerivAt.clm_apply (hasFDerivAt_const u _)).comp_hasDerivAt 0 h3
    simpa only [Function.comp_def,hz,ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply, fieldHess, u] using! h5
  exact (hq U h0).unique ((hq H E.smooth.contDiffAt).congr_of_eventuallyEq he')

theorem score_square (hF : SmoothField ℓ S F) (he : ∀ x ∈ distinctTags ℓ S N, ξ =ᶠ[𝓝 x] F) :
    avg (fun x => crA β U ξ x ^ 2) = avg (traceSq ξ) + β * avg (fieldHess U ξ) := by
  have hs := crA_smooth β E.smooth hF.smooth
  have ht := traceSq_continuous hF.smooth
  have hh := fieldHess_continuous E.smooth hF.smooth
  have hc : avg (fun x => crA β U ξ x ^ 2) = avg (fun x => crA β H F x * crA β H F x) := by
    refine E.avg_congr ?_
    filter_upwards [E.score_ae hF he] with x hx
    rw [hx, pow_two]
  have h1 : avg (traceSq ξ) = avg (traceSq F) := by
    refine E.avg_congr ?_
    filter_upwards [ae_restrict_of_ae (ae_tags E.hl S N)] with x hx
    unfold traceSq; rw [(he x hx).fderiv_eq]
  have h2 : avg (fieldHess U ξ) = avg (fieldHess H F) := by
    refine E.avg_congr ?_
    filter_upwards [ae_restrict_mem E.ens.measBox, ae_restrict_of_ae ae_injective] with x hx hi
    refine Eq.trans ?_ (E.hessian_eq hF hx hi)
    have h := (he x (elim_injective E.hl S hi hx)).eq_of_nhds
    unfold fieldHess; rw [h]
  rw [hc, E.ibp_smooth hF hs, h1, h2]
  simp_rw [differentiate_score β E.smooth hF.smooth]
  rw [E.avg_add (crA_smooth β E.smooth hF.transport.smooth).continuous
      (show Continuous (fun x => traceSq F x + β * fieldHess H F x) from ht.add (hh.const_mul β)), E.mean_score hF.transport, zero_add,
    E.avg_add ht (hh.const_mul β), E.avg_scale]

end FrozenLaw
end LJ.Low
