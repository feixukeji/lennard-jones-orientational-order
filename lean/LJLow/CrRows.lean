import LJLow.CrProduct

/-! # Lemma 11.2(b). Row estimates for the derivative on distinct configurations -/

open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace LJ.Low
open LJ LowStatement
open LJ.Local (eu lat)

variable {S B : Finset Site} {N R : ℕ} {ℓ τ Cψ : ℝ} {θ₀ θ₁ : ℝ → ℝ}
  {ψ : Plane → ℝ} {x : Mob N}

lemma patch_radius (hl : 0 < ℓ) (hr : 1 ≤ R) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ τ, 0 < τ → τ ≤ 1/100 → ∀ Y z Φ, IsPattern ℓ τ R Y z Φ →
      ∀ v ∈ patSet R, ‖Φ v - z‖ ≤ d := by
  obtain ⟨C,hc,h⟩ := exists_patC hr
  refine ⟨C * (1/50) * ℓ + (R + (R:ℝ)) * (2 * ℓ), by positivity, ?_⟩
  intro τ ht hτ Y z Φ hp v hv
  have h0 := pattern_edges hl hp 0 (zero_mem_patSet R) 0 (by simpa using eu_mem_patSet hr 0)
  rw [zero_add] at h0
  have h1 : ‖Φ (eu 0) - Φ 0‖ ≤ 2 * ℓ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    linarith [(abs_le.mp h0).2, mul_le_mul_of_nonneg_right hτ (sq_nonneg ℓ),sq_nonneg ℓ]
  have h2 := h _ _ Φ hl (by positivity : 0 ≤ 2 * τ) (by linarith) (pattern_edges hl hp) hp.orient v hv
  have h3 := (mem_patSet.mp hv).1
  have h4 : |(v.1 : ℝ)| + |(v.2 : ℝ)| ≤ (R:ℝ) + R :=
    add_le_add (by exact_mod_cast abs_le.mpr h3.1) (by exact_mod_cast abs_le.mpr h3.2)
  rw [← hp.zero]
  exact (norm_le_norm_sub_add _ (lat (Φ (eu 0) - Φ 0) v)).trans (add_le_add
    (h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hc) hl.le))
    ((norm_lat_le _ _).trans (mul_le_mul h4 h1 (norm_nonneg _) (by positivity))))

noncomputable def rowD (F : Mob N → Mob N) (x : Mob N) (i : Fin N) :=
  fderiv ℝ (fun y => F y i) x

lemma rowD_apply {F : Mob N → Mob N} (hf : DifferentiableAt ℝ F x) (i : Fin N) (u : Mob N) :
    rowD F x i u = fderiv ℝ F x u i := by
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Plane) i).hasFDerivAt.comp
    x hf.hasFDerivAt
  exact congrArg (fun A : Mob N →L[ℝ] Plane => A u) h.fderiv

/-- A nonzero derivative requires an active configuration arbitrarily close by. -/
lemma row_patch (hl : 0 < ℓ) (ht : 0 < τ) (ht' : τ ≤ 1/100) (hθ : Cutoffs θ₀ θ₁)
    (hi : Function.Injective (atTag (S := S) ℓ x)) {i : Fin N}
    (hd : rowD (crField θ₀ θ₁ ψ B ℓ τ R S) x i ≠ 0) :
    ∃ L : Site → Tag S N, ∀ᶠ y in 𝓝 x, IsPattern ℓ τ R (frozenConf ℓ S y) (y i) (atTag ℓ y ∘ L) := by
  have hn : ∃ᶠ y in 𝓝 x, crField θ₀ θ₁ ψ B ℓ τ R S y i ≠ 0 := by
    by_contra hv
    have h : (fun y => crField θ₀ θ₁ ψ B ℓ τ R S y i) =ᶠ[𝓝 x] fun _ => 0 := by
      exact (not_frequently.mp hv).mono fun _ hy => not_not.mp hy
    exact hd (h.fderiv_eq.trans (fderiv_const_apply (𝕜 := ℝ) _))
  have hu : ∀ᶠ y in 𝓝 x, ‖x - y‖ < τ * ℓ / 80 := by
    filter_upwards [Metric.ball_mem_nhds x (show 0 < τ * ℓ / 80 by positivity)] with y hy
    rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at hy
  obtain ⟨z,hz,hzi,hzx⟩ := (hn.and_eventually ((tag_inj_near hl hi).and hu)).exists
  obtain ⟨L,hL⟩ := active_of_nonzero hl ht hθ hzi hz
  refine ⟨L,hu.mono fun y hy => hL.persist hl ht ht' ?_⟩
  rw [norm_sub_rev] at hzx
  linarith [norm_sub_le_norm_sub_add_norm_sub z x y]

lemma row_separated (hl : 0 < ℓ) (ht : 0 < τ) (ht' : τ ≤ 1/100) (hθ : Cutoffs θ₀ θ₁)
    (hi : Function.Injective (atTag (S := S) ℓ x)) {i : Fin N}
    (hd : rowD (crField θ₀ θ₁ ψ B ℓ τ R S) x i ≠ 0) (j : Fin N) (hj : i ≠ j) :
    8 / 10 * ℓ ≤ ‖x i - x j‖ := by
  obtain ⟨L,hL⟩ := row_patch hl ht ht' hθ hi hd
  have hp := hL.self_of_nhds
  have hne : x j ≠ x i := fun h => hj (Sum.inl.inj (hi (a₁ := .inl i) (a₂ := .inl j) h.symm))
  have := hp.sep 0 (zero_mem_patSet R) (x j) (Or.inl ⟨j,rfl⟩) (by rwa [hp.zero])
  rw [hp.zero, norm_sub_rev] at this
  exact this.le

lemma patchD_le (L : Site → Tag S N) (B : Finset Site) (R : ℕ) :
    ‖patchD B R L‖ ≤ ∑ v ∈ patSet R, |fieldKer B v| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (tagD_le _)

lemma wall_at (hw : WallCut ℓ Cψ S ψ) (x : Mob N) (i : Fin N) :
    CutAt x (fun y => ψ (y i)) |Cψ| := by
  have h := hw.smooth.differentiable (by simp) (x i)
  have hd := h.hasFDerivAt.comp (f := fun y : Mob N => y i) x (hasFDerivAt_apply i x)
  refine ⟨hw.mem _, hd.differentiableAt, ?_⟩
  change ‖fderiv ℝ (ψ ∘ (fun y : Mob N => y i)) x‖ ≤ _
  rw [hd.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (tagD_le (S := S) (N := N) (Sum.inl i))).trans
      ((hw.bound _).trans (le_abs_self _)))

theorem row_uniform (hl : 0 < ℓ) (ht : 0 < τ) (ht' : τ ≤ 1/100) (hR : 1 ≤ R)
    (hm : ∑ v ∈ patSet R, fieldKer B v = 0) (hθ : Cutoffs θ₀ θ₁)
    (hc : ∀ Y z Φ, IsPattern ℓ τ R Y z Φ → patField θ₀ θ₁ B ℓ τ R Y z = patVal θ₀ θ₁ B ℓ τ R Y Φ)
    (Cψ : ℝ) :
    ∃ d C : ℝ, 0 ≤ d ∧ 0 ≤ C ∧ ∀ S ψ, WallCut ℓ Cψ S ψ → ∀ N (x : Mob N),
      Function.Injective (atTag (S := S) ℓ x) → ∀ i,
      ‖rowD (crField θ₀ θ₁ ψ B ℓ τ R S) x i‖ ≤ C * (1 + √((nearTags hl S x (x i) d).card : ℝ)) := by
  obtain ⟨d,hd,hp⟩ := patch_radius hl hR
  obtain ⟨A,hA,ha⟩ := bondFactor_est hl ht ht' hθ
  obtain ⟨D,hD,he⟩ := sepFactor_est hl hθ
  let W := ∑ v ∈ patSet R, |fieldKer B v|
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let U : ℝ := |Cψ| + (patSet R).card * (3 * (2*A))
  let V : ℝ := (patSet R).card * (2*D)
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hconst := add_nonneg hW (mul_nonneg (add_nonneg hU hV) (mul_nonneg hW hd))
  refine ⟨2*ℓ + d, W + (U+V) * (W*d), by positivity, hconst, ?_⟩
  intro S ψ hw N x hi i
  by_cases hz : rowD (crField θ₀ θ₁ ψ B ℓ τ R S) x i = 0
  · rw [hz, norm_zero]; exact mul_nonneg hconst (add_nonneg zero_le_one (Real.sqrt_nonneg _))
  obtain ⟨L,hL⟩ := row_patch hl ht ht' hθ hi hz
  let J := √((nearTags hl S x (x i) (2*ℓ + d)).card : ℝ)
  have hj : 0 ≤ J := Real.sqrt_nonneg _
  let f := fun y => ψ (y i) * patCut θ₀ θ₁ ℓ τ R (frozenConf ℓ S y) (atTag ℓ y ∘ L)
  let P := fun y => ∑ v ∈ patSet R, fieldKer B v • atTag ℓ y (L v)
  have hy : ∀ v ∈ patSet R, ‖atTag ℓ x (L v) - x i‖ ≤ d := hp τ ht ht' _ _ _ hL.self_of_nhds
  have hC : CutAt x f (U + V * J) := by
    have h1 := bond_product_bound hθ hA ha L R x
    have h2 := CutAt.prod (patSet R) (f := fun v y => ∏ᶠ w ∈ frozenConf ℓ S y \ {atTag ℓ y (L v)},
      θ₁ (‖w - atTag ℓ y (L v)‖ / ℓ)) (fun v hv => sep_product_bound hl hθ hD he hi (x i) (L v) (hy _ hv))
    have h3 := (wall_at hw x i).mul (h1.mul h2)
    unfold U V
    rw [add_assoc, mul_assoc _ (2 * D)]
    exact h3
  have hP : HasFDerivAt P (patchD B R L) x := by
    unfold P patchD
    exact HasFDerivAt.fun_sum fun v _ => (tag_deriv ℓ x (L v)).const_smul (fieldKer B v)
  have hP0 : ‖P x‖ ≤ W * d := by
    have h : P x = ∑ v ∈ patSet R, fieldKer B v • (atTag ℓ x (L v) - x i) := by
      simp only [P, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hm, zero_smul, sub_zero]
    rw [h]
    unfold W
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v hv => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hy _ hv) (abs_nonneg _)
  have heq : (fun y => crField θ₀ θ₁ ψ B ℓ τ R S y i) =ᶠ[𝓝 x] f • P := by
    filter_upwards [hL] with y h
    rw [crField, hc _ _ _ h, patVal, smul_smul]; rfl
  unfold rowD
  rw [heq.fderiv_eq, (hC.diff.hasFDerivAt.smul hP).fderiv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC.range.1, ContinuousLinearMap.norm_smulRight_apply]
  have h1 := (mul_le_of_le_one_left (norm_nonneg _) hC.range.2).trans (patchD_le L B R)
  have h2 := mul_le_mul hC.bound hP0 (norm_nonneg _) (by positivity)
  refine (add_le_add h1 h2).trans ?_
  change W + (U + V * J) * (W*d) ≤ (W + (U+V) * (W*d)) * (1 + J)
  linarith only [mul_nonneg hW hj, mul_nonneg hV (mul_nonneg hW hd),
    mul_nonneg hU (mul_nonneg (mul_nonneg hW hd) hj)]

end LJ.Low
