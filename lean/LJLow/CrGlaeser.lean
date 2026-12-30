import LJLow.CrSecond

/-!
# A derivative bound for smooth cutoffs

The square-root estimate on the derivative follows directly from the
second derivative bound, even for the weaker Cutoffs predicate.
-/

open Set Filter Topology
open scoped ContDiff
namespace LJ.Low
open LJ LowStatement

private lemma compact_lip {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, ‖g y - g x‖ ≤ L * ‖y - x‖ := by
  obtain ⟨L,hl⟩ := (HasCompactSupport.fderiv ℝ hs).exists_bound_of_continuous
    (hg.continuous_fderiv (by simp))
  refine ⟨L, (norm_nonneg _).trans (hl 0), fun x y => ?_⟩
  exact (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (x := x) (y := y) (f := g)
    (fun z _ => hg.differentiable (by simp) z) (fun z _ => hl z) (mem_univ _) (mem_univ _)

lemma upper_gradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hu : ∀ x, f x ≤ 1)
    (hs : HasCompactSupport (fderiv ℝ f)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ C * √(1 - f x) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  obtain ⟨L,h0,lip⟩ := compact_lip hd hs
  refine ⟨1 + L, by positivity, fun x => ?_⟩
  rcases (hu x).eq_or_lt with hx | hx
  · have hm : IsLocalMax f x := Eventually.of_forall fun y => (hu y).trans hx.ge
    rw [hm.fderiv_eq_zero, norm_zero]
    positivity
  let t := √(1 - f x)
  have ht : 0 < t := Real.sqrt_pos_of_pos (sub_pos.mpr hx)
  have ht2 : t ^ 2 = 1 - f x := Real.sq_sqrt (sub_nonneg.mpr hx.le)
  have step : ∀ u : E, ‖u‖ = 1 → fderiv ℝ f x u ≤ (1 + L) * t := by
    intro u hu'
    let y := x + t • u
    have hy : ‖y - x‖ = t := by simp [y,norm_smul,Real.norm_eq_abs,abs_of_pos ht,hu']
    have h := (convex_closedBall x t : Convex ℝ _).norm_image_sub_le_of_norm_fderiv_le'
      (f := f) (x := x) (y := y) (φ := fderiv ℝ f x) (C := L * t)
      (fun z _ => hf.differentiable (by simp) z)
      (fun z hz => (lip x z).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hz) h0))
      (Metric.mem_closedBall_self ht.le) (mem_closedBall_iff_norm.mpr hy.le)
    rw [hy, show y - x = t • u by simp [y], map_smul, smul_eq_mul, Real.norm_eq_abs] at h
    refine le_of_mul_le_mul_left ?_ ht
    linarith only [(abs_le.mp h).1, hu y, ht2]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun u hu' => ?_
  rw [Real.norm_eq_abs, abs_le]
  have h := step (-u) (by simpa using hu')
  rw [map_neg] at h
  exact ⟨by linarith only [h], step u hu'⟩

noncomputable def sepFactor (θ : ℝ → ℝ) (ℓ : ℝ) (v : Plane) : ℝ := θ (‖v‖ / ℓ)

variable {θ₀ θ₁ : ℝ → ℝ} {ℓ τ : ℝ}

lemma sepFactor_smooth (h : Cutoffs θ₀ θ₁) (ℓ : ℝ) : ContDiff ℝ ∞ (sepFactor θ₁ ℓ) := by
  refine contDiff_iff_contDiffAt.mpr fun v => ?_
  by_cases hv : v = 0
  · subst v
    have ht : Continuous fun w : Plane => ‖w‖ / ℓ := by fun_prop
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(ht.tendsto 0).eventually (gt_mem_nhds
      (show ‖(0 : Plane)‖ / ℓ < 0.85 by norm_num))] with w hw
    exact h.zero₁ _ hw.le
  · exact h.smooth₁.contDiffAt.comp v ((contDiffAt_id.norm ℝ hv).div_const ℓ)

lemma sepFactor_est (hl : 0 < ℓ) (h : Cutoffs θ₀ θ₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ (sepFactor θ₁ ℓ) x‖ ≤ C * √(1 - sepFactor θ₁ ℓ x) := by
  refine upper_gradient (sepFactor_smooth h ℓ) (fun v => (h.mem₁ _).2)
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ℓ) ?_)
  intro v hv
  rw [mem_closedBall_zero_iff]
  by_contra! he
  have hx : sepFactor θ₁ ℓ v = 1 := h.one₁ _ ((le_div_iff₀ hl).mpr (by linarith))
  have hm : IsLocalMax (sepFactor θ₁ ℓ) v := .of_forall fun y => (h.mem₁ _).2.trans hx.ge
  exact hv hm.fderiv_eq_zero

noncomputable def bondFactor (θ : ℝ → ℝ) (ℓ τ : ℝ) (v : Plane) : ℝ :=
  θ ((‖v‖ ^ 2 / ℓ ^ 2 - 1) / τ)

lemma bondFactor_smooth (h : Cutoffs θ₀ θ₁) (ℓ τ : ℝ) : ContDiff ℝ ∞ (bondFactor θ₀ ℓ τ) :=
  h.smooth₀.comp ((((contDiff_norm_sq ℝ).div_const _).sub contDiff_const).div_const _)

lemma bondFactor_est (hl : 0 < ℓ) (ht : 0 < τ) (ht' : τ ≤ 1/100) (h : Cutoffs θ₀ θ₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ (bondFactor θ₀ ℓ τ) x‖ ≤ C := by
  have hs : HasCompactSupport (bondFactor θ₀ ℓ τ) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * ℓ)) ?_
    intro v hv
    rw [mem_closedBall_zero_iff]
    by_contra! hc
    apply hv
    apply h.zero₀
    refine le_trans ?_ (le_abs_self _)
    rw [le_div_iff₀ ht, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (show 0 ≤ 2 * ℓ by positivity) hc.le 2,
      mul_le_mul_of_nonneg_right ht' (sq_nonneg ℓ),sq_nonneg ℓ]
  obtain ⟨C,hc⟩ := (hs.fderiv ℝ).exists_bound_of_continuous
    ((bondFactor_smooth h _ _).continuous_fderiv (by simp))
  exact ⟨C, (norm_nonneg _).trans (hc 0),hc⟩

end LJ.Low
