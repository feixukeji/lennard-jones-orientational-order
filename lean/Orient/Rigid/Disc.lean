import Orient.External
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! A nowhere vanishing displacement on a disc has a continuous argument.
On the boundary it must point radially outwards somewhere. -/
open LJ Set Metric
noncomputable section
namespace Orient.Rigid

private lemma outward_angle {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (p : ℝ → X) (hp : Continuous p) (A : X → ℝ) (hA : Continuous A) :
    ∃ t, A (p t) = t := by
  have h := isCompact_range hA
  obtain ⟨a, ha⟩ := h.bddBelow
  obtain ⟨b, hb⟩ := h.bddAbove
  have lo (x : X) : a ≤ A x := ha (mem_range_self _)
  have hi (x : X) : A x ≤ b := hb (mem_range_self _)
  obtain ⟨t, -, ht⟩ := exists_mem_Icc_isFixedPt (hA.comp hp).continuousOn
    ((lo (p 0)).trans (hi (p 0))) (lo _) (hi _)
  exact ⟨t, ht⟩

private lemma polar (z : ℂ) :
    z.exp = Real.exp z.re • Complex.exp (z.im * Complex.I) := by
  rw [Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

theorem disc : DiscFixedPoint := by
  intro x r hr f hf hm
  by_contra! hne
  let B := closedBall x r
  let o : B := ⟨x, mem_closedBall_self hr⟩
  have hc : Convex ℝ B := convex_closedBall x r
  let _ := hc.locallyPathConnectedSpace
  let _ := hc.contractibleSpace ⟨x, o.property⟩
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall x r)
  let e : ℂ ≃ₗᵢ[ℝ] Plane := Complex.isometryOfOrthonormal (EuclideanSpace.basisFun _ _)
  let g : C(B, ℂ) := ⟨fun y => e.symm (f y - y.val),
    e.symm.continuous.comp ((continuousOn_iff_continuous_domRestrict.mp hf).sub
      continuous_subtype_val)⟩
  have hg (y : B) : g y ≠ 0 := by
    change e.symm (f y - y.val) ≠ 0
    exact fun he => hne y y.property (e.symm.injective (sub_eq_zero.mp (by rwa [map_sub] at he)))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    g (Complex.exp_log (hg o)) (fun y => hg y)
  let dir (t : ℝ) := e (Complex.exp (t * Complex.I))
  have unit (t : ℝ) : ‖dir t‖ = 1 := by simp [dir, Complex.norm_exp]
  let p : ℝ → B := fun t => ⟨x + r • dir t, by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, unit,
      Real.norm_of_nonneg hr, mul_one]⟩
  have hp : Continuous p := by unfold p dir; fun_prop
  obtain ⟨t, ht⟩ := outward_angle p hp (fun y => (L y).im)
    (Complex.continuous_im.comp L.continuous)
  have heq : Complex.exp (L (p t)) = e.symm (f (p t) - (p t).val) := congrFun hL (p t)
  rw [polar, ht] at heq
  have hd : f (p t) - (p t).val = Real.exp (L (p t)).re • dir t := by
    simpa only [dir, LinearIsometryEquiv.apply_symm_apply, map_smul] using congrArg e heq.symm
  have hfar : f (p t) - x = (Real.exp (L (p t)).re + r) • dir t := by
    rw [add_smul, ← hd]
    change f (p t) - x = f (p t) - (x + r • dir t) + r • dir t
    abel
  have hb := mem_closedBall.mp (hm (p t).property)
  rw [dist_eq_norm, hfar, norm_smul, unit, mul_one, Real.norm_of_nonneg (by positivity)] at hb
  exact (lt_add_of_pos_left r (Real.exp_pos _)).not_ge hb

end Orient.Rigid
