import LJLow.CrPolar

/-! # Lemma 11.6. Removing particles outside the good squares, equation (gr) -/

open MeasureTheory Set Filter Topology
namespace LJ.Low.Index
open LJ LowStatement SPair

variable {R N : ℕ} {m n ℓ : ℝ} {B : Finset Site}

private lemma collect {A K L J M ε : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hJ : 0 ≤ J) (he : 0 < ε) :
    ∃ C t : ℝ, 0 ≤ C ∧ 0 < t ∧ t ≤ 1 ∧ ∀ U V W E δ a b : ℝ, 0 ≤ δ →
      U ≤ K * δ → V ≤ L * E → W ≤ J * E →
      2 * t * (a - b) ≤ A * (8 * t ^ 2 * U + 2 * V + (3*M)^2 * W) →
      a ≤ b + ε * δ + C * E := by
  let t := ε / (4 * A * K + ε)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := div_le_one_of_le₀ (by linarith [mul_nonneg hA hK]) (by positivity)
  let C := A * (2 * L + (3*M)^2 * J) / (2*t)
  have hc : 2 * t * C = A * (2 * L + (3*M)^2 * J) := by unfold C; field_simp
  have h1 : 4 * A * K * t ≤ ε := by
    have h : (4*A*K+ε)*t = ε := by unfold t; field_simp
    linarith [mul_pos ht he]
  refine ⟨C,t,by unfold C; positivity,ht,ht',?_⟩
  intro U V W E δ a b hδ hu hv hw h
  apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
  linarith only [h,congrArg (fun y => y * E) hc,
    mul_le_mul_of_nonneg_left hu (show 0 ≤ 8*A*t^2 by positivity),
    mul_le_mul_of_nonneg_left hv hA,
    mul_le_mul_of_nonneg_left hw (show 0 ≤ A*(3*M)^2 by positivity),
    mul_le_mul_of_nonneg_right h1 (mul_nonneg ht.le hδ)]

/-- Remove exactly the rows in T. -/
noncomputable def remove (T : Finset (Fin N)) (u : Mob N) : Mob N := fun i => if i ∈ T then 0 else u i

lemma sq_removed (T : Finset (Fin N)) (u : Mob N) :
    sqLength (u - remove T u) = ∑ i ∈ T, ‖u i‖ ^ 2 := by
  unfold sqLength
  rw [← Finset.sum_subset (Finset.subset_univ T) (fun i _ hi => by simp [remove,hi])]
  exact Finset.sum_congr rfl fun i hi => by simp [remove,hi]

/-- Uniform in the index of the energy density. No condition is imposed on
the number of squares or the discarded labels. -/
theorem restrict_hessian (P : SPair m n ℓ) (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ)
    (hR : 1 ≤ R) (hB : B.Nonempty) (hr : ∀ v ∈ B, rot60 v ∈ B)
    (hs : ∀ v, fieldKer B v ≠ 0 → hexLen v ≤ R - 1) {ε : ℝ} (he : 0 < ε) :
    ∃ C d : ℝ, 0 ≤ C ∧ 0 ≤ d ∧ ∀ τ, 0 < τ → τ ≤ 1/100 →
    ∀ θ₀ θ₁, Cutoffs θ₀ θ₁ → ∀ Cψ S ψ, WallCut ℓ Cψ S ψ →
    ∀ x ∈ confs (voronoiUnion ℓ S) S.card, Function.Injective (atTag (S := S) ℓ x) →
    ∀ G γ, P.K.Minorant G γ → ∀ (Q : Finset Plane) (M ρ : ℝ), d ≤ ρ →
    (∀ i, x i ∈ interiors Q M (19 * ρ) → ∀ j, i ≠ j → 8/10 * ℓ ≤ ‖x i - x j‖) →
    ∀ T : Finset (Fin S.card), (∀ i ∈ T, x i ∉ interiors Q M (16 * ρ)) →
      let U : Mob S.card → ℝ := frozenEnergy m n ℓ S
      let ξ := crField θ₀ θ₁ ψ B ℓ τ R S x
      let H := fderiv ℝ (fderiv ℝ U) x
      H ξ ξ ≤ H (remove T ξ) (remove T ξ) + ε * P.dB S x +
        C * energy P G (frY ℓ S x) (interiors Q M (19 * ρ))ᶜ := by
  obtain ⟨A,hA,ha⟩ := schur_difference hn hm hl
  obtain ⟨K,hK,hk⟩ := field_length P hn hm hl hR hB hr hs
  obtain ⟨d,L,hd,hL,hu⟩ := outside_length P hl hR hB hr hs
  obtain ⟨J,hJ,hj⟩ := crowd_bound P hl
  obtain ⟨D,hD,hb⟩ := crField_bound hR hB hr hs
  obtain ⟨C,t,hC,ht,ht',hh⟩ := collect (M := D * (1/100) * ℓ) hA hK hL hJ he
  refine ⟨C,d,hC,hd,?_⟩
  intro τ hτ hτ' θ₀ θ₁ hθ Cψ S ψ hw x hx hi G γ hg Q M ρ hρ hsep T hT
  let ξ := crField θ₀ θ₁ ψ B ℓ τ R S x
  let A₀ := (interiors Q M (19 * ρ))ᶜ
  have h1 : ∀ i, ‖ξ i‖ ≤ D * (1/100) * ℓ := fun i =>
    (hb _ _ hl hτ hτ' _ _ hθ _ _ _ hw _ x i).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ' hD) hl.le)
  have h2 := ha S _ x ξ (remove T ξ) _ _ hx (mobile_inj hi) (isolated_field (mobile_inj hi)) h1
    (fun i => by unfold remove; split <;> simp) ht ht'
  have h3 : 0 ≤ P.dB S x := by
    have h := (energy_nonneg _ _ _ _).trans (energy_total P hn hm hl hi hg).2
    linarith
  have h4 := hk τ hτ hτ' _ _ hθ _ _ _ hw x hi
  have heq : P.dB S x = frozenEnergy m n ℓ S x - crystalEnergy m n ℓ S := by
    unfold SPair.dB
    rw [Fintype.card_fin,sub_self,mul_zero,sub_zero]; rfl
  rw [← heq] at h4
  refine hh _ _ _ _ _ _ _ h3 h4 ?_ (hj _ _ x hi G A₀ (fun i h => hsep i (notMem_compl_iff.mp h))) h2
  rw [sq_removed]
  refine hu τ hτ hτ' _ _ hθ _ _ _ hw _ x hi G A₀ T ?_
  intro i hii z hz hh'
  obtain ⟨q,hq,hz'⟩ := mem_iUnion₂.mp hh'
  rw [norm_sub_rev] at hz
  exact hT i hii (mem_iUnion₂.mpr ⟨q,hq,Sqi_mono (show 16*ρ ≤ 19*ρ - d by linarith)
    (Sqi_near hz' hz)⟩)

end LJ.Low.Index
