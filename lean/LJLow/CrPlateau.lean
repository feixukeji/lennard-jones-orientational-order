import LJLow.CrLabels

/-! # Lemma 11.2(d). The exact derivative in the uncut part of a pattern -/

open Set Filter Topology
namespace LJ.Low
open LJ LowStatement
open LJ.Local (eu cross)

variable {N R : ℕ} {S B : Finset Site} {ℓ τ : ℝ} {θ₀ θ₁ : ℝ → ℝ}
  {ψ : Plane → ℝ} {x : Fin N → Plane} {i : Fin N}

/-- A fixed assignment remains a pattern near a good configuration.
The separation margin is uniform even for infinitely many frozen labels. -/
lemma tag_pattern_near (hℓ : 0 < ℓ) (hi : Function.Injective (atTag (S := S) ℓ x))
    (L : Site → Tag S N) (hp : IsPattern ℓ τ R (frozenConf ℓ S x) (x i) (atTag ℓ x ∘ L))
    (hs : ∀ v ∈ patSet R, ∀ z ∈ frozenConf ℓ S x, z ≠ atTag ℓ x (L v) →
      0.9 * ℓ ≤ ‖z - atTag ℓ x (L v)‖) :
    ∀ᶠ y in 𝓝 x, IsPattern ℓ τ R (frozenConf ℓ S y) (y i) (atTag ℓ y ∘ L) := by
  have hz : L 0 = Sum.inl i := hi hp.zero
  let edge := fun v k y => atTag ℓ y (L (v + eu k)) - atTag ℓ y (L v)
  have hc : ∀ v k, Continuous (edge v k) := fun _ _ => (tag_cont _ _).sub (tag_cont _ _)
  have he : ∀ᶠ y in 𝓝 x, ∀ v ∈ patSet R, ∀ k, v + eu k ∈ patSet R →
      |‖edge v k y‖ ^ 2 / ℓ ^ 2 - 1| < 2 * τ := by
    refine (eventually_all_finset _).mpr fun v hv => eventually_all.mpr fun k => ?_
    by_cases hk : v + eu k ∈ patSet R
    · have hf : Continuous fun y => |‖edge v k y‖ ^ 2 / ℓ ^ 2 - 1| :=
        ((((hc v k).norm.pow 2).div_const _).sub continuous_const).abs
      exact ((hf.tendsto x).eventually (gt_mem_nhds (hp.near v hv k hk))).mono fun _ h _ => h
    · exact .of_forall fun _ h => (hk h).elim
  have ho : ∀ᶠ y in 𝓝 x, ∀ v ∈ patSet R, ∀ k, v + eu k ∈ patSet R → v + eu (k+1) ∈ patSet R →
      0 < cross (edge v k y) (edge v (k+1) y) := by
    refine (eventually_all_finset _).mpr fun v hv => eventually_all.mpr fun k => ?_
    by_cases h : v + eu k ∈ patSet R ∧ v + eu (k+1) ∈ patSet R
    · have hf : Continuous fun y => cross (edge v k y) (edge v (k+1) y) := by
        have h0 := hc v k
        have h1 := hc v (k+1)
        unfold cross
        fun_prop
      exact ((hf.tendsto x).eventually (lt_mem_nhds (hp.orient v hv k h.1 h.2))).mono fun _ hh _ _ => hh
    · exact .of_forall fun _ h1 h2 => (h ⟨h1,h2⟩).elim
  filter_upwards [tag_inj_near hℓ hi, he, ho,
    Metric.ball_mem_nhds x (show 0 < ℓ / 20 by positivity)] with y hy he' ho' hd
  refine ⟨by rw [Function.comp_apply, hz]; rfl, ?_, ?_, he', ho', ?_⟩
  · intro v _
    rw [← tag_range]; exact ⟨L v,rfl⟩
  · intro v hv w hw hh
    exact hp.inj hv hw (congrArg (atTag ℓ x) (hy hh))
  · intro v hv z hz hne
    rw [← tag_range] at hz
    obtain ⟨j,rfl⟩ := hz
    have hj : atTag ℓ x j ∈ frozenConf ℓ S x := by rw [← tag_range]; exact ⟨j,rfl⟩
    have h1 := hs v hv _ hj (fun heq => hne (congrArg (atTag ℓ y) (hi heq)))
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hd
    rw [Function.comp_apply]
    linarith [tag_lower ℓ x y j (L v)]

lemma patCut_diff (hℓ : 0 < ℓ) (hi : Function.Injective (atTag (S := S) ℓ x))
    (hθ : Cutoffs θ₀ θ₁) (L : Site → Tag S N) (τ : ℝ) (R : ℕ) :
    DifferentiableAt ℝ (fun y => patCut θ₀ θ₁ ℓ τ R (frozenConf ℓ S y) (atTag ℓ y ∘ L)) x := by
  unfold patCut
  refine DifferentiableAt.mul (tag_prod_at _ _ fun v _ => tag_prod_at _ _ fun k _ => ?_)
    (tag_prod_at _ _ fun v _ => tag_product_diff hℓ hi hθ (L v))
  split_ifs
  · have hu := ((tag_deriv ℓ x (L (v + eu k))).differentiableAt.sub
      (tag_deriv ℓ x (L v)).differentiableAt).norm_sq ℝ
    simp only [Function.comp_apply, div_eq_mul_inv]
    exact (hθ.smooth₀.differentiable (by simp) _).comp x (((hu.mul_const _).sub_const _).mul_const _)
  · exact differentiableAt_const _

/-- The sum of projections gives k(v) times the identity for a mobile
label at v, and zero for each mobile label outside the patch. -/
noncomputable def patchD (B : Finset Site) (R : ℕ) (L : Site → Tag S N) :
    (Fin N → Plane) →L[ℝ] Plane :=
  ∑ v ∈ patSet R, fieldKer B v • tagD (L v)

theorem crField_plateau (hℓ : 0 < ℓ) (ht : 0 < τ)
    (hi : Function.Injective (atTag (S := S) ℓ x)) (hθ : Cutoffs θ₀ θ₁)
    (hc : ∀ Y x Φ, IsPattern ℓ τ R Y x Φ → patField θ₀ θ₁ B ℓ τ R Y x = patVal θ₀ θ₁ B ℓ τ R Y Φ)
    (L : Site → Tag S N) (hp : IsPattern ℓ τ R (frozenConf ℓ S x) (x i) (atTag ℓ x ∘ L))
    (hs : ∀ v ∈ patSet R, ∀ z ∈ frozenConf ℓ S x, z ≠ atTag ℓ x (L v) →
      0.9 * ℓ ≤ ‖z - atTag ℓ x (L v)‖)
    (hb : ∀ v ∈ patSet R, ∀ k, v + eu k ∈ patSet R →
      |‖atTag ℓ x (L (v + eu k)) - atTag ℓ x (L v)‖ ^ 2 / ℓ ^ 2 - 1| ≤ τ)
    (hw : ∀ᶠ z in 𝓝 (x i), ψ z = 1) :
    crField θ₀ θ₁ ψ B ℓ τ R S x i = ∑ v ∈ patSet R, fieldKer B v • atTag ℓ x (L v) ∧
    HasFDerivAt (fun y => crField θ₀ θ₁ ψ B ℓ τ R S y i) (patchD B R L) x := by
  let χ := fun y => patCut θ₀ θ₁ ℓ τ R (frozenConf ℓ S y) (atTag ℓ y ∘ L)
  let P := fun y => ∑ v ∈ patSet R, fieldKer B v • atTag ℓ y (L v)
  have he : (fun y => crField θ₀ θ₁ ψ B ℓ τ R S y i) =ᶠ[𝓝 x] (χ • P) := by
    filter_upwards [tag_pattern_near hℓ hi L hp hs, ((continuous_apply i).tendsto x).eventually hw] with y hy hy'
    rw [crField, hy', one_smul, hc _ _ _ hy]; rfl
  have h1 : χ x = 1 := patCut_one hθ ht hb (fun v hv z hz hne =>
    (le_div_iff₀ hℓ).mpr (hs v hv z hz hne))
  have hm : IsLocalMax χ x := Eventually.of_forall fun y =>
    (patCut_range hθ ℓ τ R (frozenConf ℓ S y) (atTag ℓ y ∘ L)).2.trans h1.ge
  have hχ : HasFDerivAt χ (fderiv ℝ χ x) x := (patCut_diff hℓ hi hθ L τ R).hasFDerivAt
  have hP : HasFDerivAt P (patchD B R L) x := by
    unfold P patchD
    exact HasFDerivAt.fun_sum fun v _ => (tag_deriv ℓ x (L v)).const_smul (fieldKer B v)
  refine ⟨he.eq_of_nhds.trans ?_, he.hasFDerivAt_iff.mpr ?_⟩
  · change χ x • P x = P x
    rw [h1, one_smul]
  · simpa only [hm.fderiv_eq_zero, h1, one_smul, ContinuousLinearMap.zero_smulRight, add_zero] using hχ.smul hP

lemma patchD_mobile {L : Site → Tag S N} (h : InjOn L (patSet R)) {v : Site}
    (hv : v ∈ patSet R) (he : L v = Sum.inl i) (u : Plane) :
    patchD B R L (Pi.single i u) = fieldKer B v • u := by
  rw [patchD, _root_.sum_apply, Finset.sum_eq_single_of_mem v hv]
  · rw [he, _root_.smul_apply]
    change fieldKer B v • (Pi.single i u : Fin N → Plane) i = _
    rw [Pi.single_eq_same]
  · intro w hw hne
    have h1 : L w ≠ Sum.inl i := fun ha => hne (h hw hv (ha.trans he.symm))
    rw [_root_.smul_apply]
    cases hg : L w with
    | inl j =>
      have hj : j ≠ i := fun hji => h1 (hji ▸ hg)
      change fieldKer B w • (Pi.single i u : Fin N → Plane) j = 0
      rw [Pi.single_eq_of_ne hj, smul_zero]
    | inr p => simp [tagD]

lemma patchD_outside {L : Site → Tag S N} (h : ∀ v ∈ patSet R, L v ≠ Sum.inl i)
    (u : Plane) : patchD B R L (Pi.single i u) = 0 := by
  rw [patchD, _root_.sum_apply]
  refine Finset.sum_eq_zero fun v hv => ?_
  rw [_root_.smul_apply]
  cases hg : L v with
  | inl j =>
    have hj : j ≠ i := fun hji => h v hv (hji ▸ hg)
    change fieldKer B v • (Pi.single i u : Fin N → Plane) j = 0
    rw [Pi.single_eq_of_ne hj, smul_zero]
  | inr p => simp [tagD]

end LJ.Low
