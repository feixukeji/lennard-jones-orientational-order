import LJLow.CrExpectation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Second differentiation in the score identity -/

open Set Filter Topology
open scoped ContDiff
namespace LJ.Low
open LJ LowStatement

variable {N : ℕ} {ℓ : ℝ} {S : Finset Site} {F : Mob N → Mob N} {H : Mob N → ℝ}

/-- Derivative of the field in its own direction. -/
noncomputable def transport (F : Mob N → Mob N) (x : Mob N) : Mob N :=
  fderiv ℝ F x (F x)

/-- The trace of the square of the derivative. -/
noncomputable def traceSq (F : Mob N → Mob N) (x : Mob N) : ℝ :=
  ∑ j : Coord N, entry j (fderiv ℝ F x (fderiv ℝ F x (dirVec j)))

/-- The Hessian quadratic form in the direction of F. -/
noncomputable def fieldHess (H : Mob N → ℝ) (F : Mob N → Mob N) (x : Mob N) : ℝ :=
  fderiv ℝ (fderiv ℝ H) x (F x) (F x)

lemma traceSq_entries (F : Mob N → Mob N) (x : Mob N) :
    traceSq F x = ∑ j : Coord N, ∑ k : Coord N,
      entry k (fderiv ℝ F x (dirVec j)) * entry j (fderiv ℝ F x (dirVec k)) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (lin_dirVec _ ((entry j).comp (fderiv ℝ F x))).symm

lemma component_vanish {i : Fin N} {x : Mob N} (h : ContDiff ℝ ∞ F)
    (hz : ∀ᶠ y in 𝓝 x, F y i = 0) (u : Mob N) : fderiv ℝ F x u i = 0 := by
  have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Plane) i).hasFDerivAt.comp
    x (h.differentiable (by simp) x).hasFDerivAt
  have he := hd.unique ((hasFDerivAt_const (0 : Plane) x).congr_of_eventuallyEq hz)
  exact congrArg (fun A : Mob N →L[ℝ] Plane => A u) he

lemma SmoothField.transport (h : SmoothField ℓ S F) : SmoothField ℓ S (Low.transport F) where
  smooth := (h.smooth.fderiv_right (by simp)).clm_apply h.smooth
  wall := by
    intro x i p hp hd
    apply component_vanish h.smooth
    have hc : Continuous fun y : Mob N => ‖y i - triPoint ℓ p‖ := by fun_prop
    filter_upwards [(hc.tendsto x).eventually (gt_mem_nhds hd)] with y hy
    exact h.wall _ i p hp hy
  pair := by
    intro x i j hij hd
    apply component_vanish h.smooth
    have hc : Continuous fun y : Mob N => ‖y i - y j‖ := by fun_prop
    filter_upwards [(hc.tendsto x).eventually (gt_mem_nhds hd)] with y hy
    exact h.pair _ i j hij hy

lemma traceSq_continuous (h : ContDiff ℝ ∞ F) : Continuous (traceSq F) := by
  have hc := h.continuous_fderiv (by simp)
  exact continuous_finsetSum _ fun j _ => (entry j).continuous.comp
    (hc.clm_apply (hc.clm_apply continuous_const))

lemma fieldHess_continuous (hH : ContDiff ℝ ∞ H) (h : ContDiff ℝ ∞ F) :
    Continuous (fieldHess H F) := by
  have hc : ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (by simp)
  exact ((hc.continuous_fderiv (by simp)).clm_apply h.continuous).clm_apply h.continuous

lemma divg_derivative (h : ContDiff ℝ ∞ F) (x v : Mob N) :
    fderiv ℝ (divg F) x v =
      ∑ j : Coord N, entry j (fderiv ℝ (fderiv ℝ F) x v (dirVec j)) := by
  have hf : ContDiff ℝ ∞ (fderiv ℝ F) := h.fderiv_right (by simp)
  have hd := (hf.differentiable (by simp) x).hasFDerivAt
  have hj (j : Coord N) := (entry j).hasFDerivAt.comp x
    (hd.clm_apply (hasFDerivAt_const (dirVec j) x))
  have he := (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hj j)).fderiv
  rw [funext (divg_eq F)]
  simp only [Function.comp_def] at he
  rw [he, _root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

lemma transport_divg (h : ContDiff ℝ ∞ F) (x : Mob N) :
    divg (transport F) x = traceSq F x + fderiv ℝ (divg F) x (F x) := by
  have hf : ContDiff ℝ ∞ (fderiv ℝ F) := h.fderiv_right (by simp)
  have hs := h.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp)
  rw [divg_eq, traceSq, divg_derivative h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold transport
  rw [fderiv_clm_apply (hf.differentiable (by simp) x) (h.differentiable (by simp) x)]
  simp [hs (dirVec j) (F x)]

lemma differentiate_score (β : ℝ) (hH : ContDiff ℝ ∞ H) (h : ContDiff ℝ ∞ F) (x : Mob N) :
    fderiv ℝ (crA β H F) x (F x) = crA β H (transport F) x + (traceSq F x + β * fieldHess H F x) := by
  have hh : ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (by simp)
  have hm := (hh.differentiable (by simp) x).hasFDerivAt.clm_apply
    (h.differentiable (by simp) x).hasFDerivAt
  have he := ((hm.const_mul β).fun_sub ((divg_smooth h).differentiable (by simp) x).hasFDerivAt).fderiv
  unfold crA
  rw [he, transport_divg h]
  simp only [_root_.sub_apply, _root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, transport, fieldHess]
  ring

end LJ.Low
