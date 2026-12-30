import LJLow.CrSecond
import Mathlib.Analysis.Calculus.LHopital

/-! # Second differences and the Hessian in a prescribed direction -/

open MeasureTheory Filter Set Topology
open scoped ContDiff
namespace LJ.Low
open LJ LowStatement

private lemma symmetric_quotient {f g : ℝ → ℝ} {c : ℝ}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t) (hd : HasDerivAt g c 0) :
    Tendsto (fun t : ℝ => (f t + f (-t) - 2 * f 0) / t ^ 2) (𝓝[>] 0) (𝓝 c) := by
  have hn : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (continuous_neg.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact neg_ne_zero.mpr (ne_of_gt ht)
  have hn' := hn.mono_right nhdsWithin_le_nhds
  have hf := h.self_of_nhds.continuousAt.tendsto
  refine HasDerivAt.lhopital_zero_nhdsGT (f' := fun t => g t - g (-t)) (g' := fun t => 2 * t)
    ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [h.filter_mono nhdsWithin_le_nhds, hn'.eventually h] with t ht ht'
    have hu := ht'.comp t (hasDerivAt_id' t).neg
    simpa only [Function.comp_def, mul_neg_one, sub_eq_add_neg] using
      (ht.fun_add hu).sub_const (2 * f 0)
  · exact .of_forall fun t => by simpa using (hasDerivAt_id' t).fun_pow 2
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero two_ne_zero (ne_of_gt ht)
  · simpa only [Function.comp_def, sub_eq_zero.mpr (show f 0 + f 0 = 2 * f 0 by ring)] using
      (((hf.mono_left nhdsWithin_le_nhds).add (hf.comp hn')).sub_const (2 * f 0))
  · simpa using! ((continuous_id (X := ℝ)).pow 2).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  · have hh := ((hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).add (hd.tendsto_slope.comp hn)).div_const 2
    rw [show (c+c)/2 = c by ring] at hh
    refine hh.congr fun t => ?_
    simp only [Function.comp_apply, slope_def_field]
    ring

variable {N : ℕ} {m n ℓ : ℝ} {S : Finset Site} {x u : Mob N}

lemma frozenHess_limit (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ)
    (hx : x ∈ confs (voronoiUnion ℓ S) N) (hi : Function.Injective x) (u : Mob N) :
    let U : Mob N → ℝ := frozenEnergy m n ℓ S
    Tendsto (fun t : ℝ => (U (x + t • u) + U (x + (-t) • u) - 2 * U x) / t ^ 2)
      (𝓝[>] 0) (𝓝 (fderiv ℝ (fderiv ℝ U) x u u)) := by
  let U : Mob N → ℝ := frozenEnergy m n ℓ S
  have h : ContDiffAt ℝ ∞ U x :=
    ((softEnergy_smooth hn hm hl S N).contDiffAt.add (coreEnergy_smooth m n ℓ hi)).congr_of_eventuallyEq
      (frozen_decomposition hn hm hl hx)
  let line := fun t : ℝ => x + t • u
  have hd : ∀ t, HasDerivAt line u t := fun t => by
    simpa [line] using (((hasDerivAt_id' t).smul_const u).const_add x)
  have he : line 0 = x := by simp [line]
  have ht : Tendsto line (𝓝 0) (𝓝 x) := by simpa only [he] using (hd 0).continuousAt.tendsto
  have h1 : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (U ∘ line) (fderiv ℝ U (line t) u) t := by
    filter_upwards [ht.eventually ((h.of_le (m := 1) (by simp)).eventually (by simp))] with t h1
    exact (h1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hd t)
  have h2 : DifferentiableAt ℝ (fderiv ℝ U) (line 0) := by
    rw [he]; exact (h.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h3 := (h2.hasFDerivAt.clm_apply (hasFDerivAt_const u _)).comp_hasDerivAt 0 (hd 0)
  simp only [Function.comp_def,he,ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply] at h3
  have h4 := symmetric_quotient h1 h3
  simp only [Function.comp_apply,he] at h4
  exact h4

end LJ.Low
