import LJLow.CrTrace

/-! # Summing derivative errors over all exceptional particles -/

open MeasureTheory Set Filter Topology
namespace LJ.Low
open LJ LowStatement
variable {N R : ℕ} {S B : Finset Site} {ℓ τ Cψ : ℝ} {θ₀ θ₁ : ℝ → ℝ}
  {ψ : Plane → ℝ} {x : Mob N}

lemma wall_four (hl : 0 < ℓ) (hw : WallCut ℓ Cψ S ψ) {i : Fin N}
    (hg : ClearPatch ℓ τ R S x i) : ∀ᶠ z in 𝓝 (x i), ψ z = 1 := by
  filter_upwards [Metric.ball_mem_nhds (x i) hl] with z hz
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hz
  exact hw.one z fun p hp => by linarith [hg.2 p hp, norm_sub_le_norm_sub_add_norm_sub (x i) z (triPoint ℓ p)]

private lemma row_estimate {F : Mob N → Mob N} (hf : DifferentiableAt ℝ F x)
    (T : Finset (Fin N)) (d : ℝ)
    (h : ∀ i ∉ T, rowTrace (rowD F x i) i = d ∧ rowMass (rowD F x i) ≤ 2) :
    let A := ∑ i ∈ T, ‖rowD F x i‖ ^ 2
    d * N - ((|d| + 1) * T.card + A) ≤ divg F x ∧ traceSq F x ≤ 2 * N + 4 * A := by
  dsimp only
  constructor
  · rw [divg_rows hf]
    have h1 : ∑ i, (d - rowTrace (rowD F x i) i) =
        ∑ i ∈ T, (d - rowTrace (rowD F x i) i) :=
      (Finset.sum_subset (Finset.subset_univ T) (fun i _ hi => sub_eq_zero.mpr (h i hi).1.symm)).symm
    have h2 : ∑ i ∈ T, (d - rowTrace (rowD F x i) i) ≤
        ∑ i ∈ T, (|d| + 1 + ‖rowD F x i‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have ht := (abs_le.mp (rowTrace_bound (rowD F x i) i)).1
      linarith [le_abs_self d, sq_nonneg (‖rowD F x i‖ - 1)]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h2
    linarith
  · refine (traceSq_le_rows hf).trans ?_
    have h1 : ∑ i ∈ T, rowMass (rowD F x i) ≤ 4 * ∑ i ∈ T, ‖rowD F x i‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun _ _ => rowMass_bound _
    have h2 : ∑ i ∈ Tᶜ, rowMass (rowD F x i) ≤ 2 * N := by
      have ht : (Tᶜ.card : ℝ) ≤ N := by exact_mod_cast (Finset.card_le_univ Tᶜ).trans_eq (Fintype.card_fin N)
      refine (Finset.sum_le_card_nsmul _ _ 2 (fun i hi => (h i (Finset.mem_compl.mp hi)).2)).trans ?_
      rw [nsmul_eq_mul]; linarith
    rw [← Finset.sum_add_sum_compl T]
    linarith

theorem derivative_cost (hl : 0 < ℓ) (ht : 0 < τ) (ht' : τ ≤ 1/100) (hR : 1 ≤ R)
    (hm : ∑ v ∈ patSet R, fieldKer B v = 0) (hθ : Cutoffs θ₀ θ₁)
    (hc : ∀ Y z Φ, IsPattern ℓ τ R Y z Φ → patField θ₀ θ₁ B ℓ τ R Y z = patVal θ₀ θ₁ B ℓ τ R Y Φ)
    (Cψ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S ψ, WallCut ℓ Cψ S ψ → ∀ N (x : Mob N),
    Function.Injective (atTag (S := S) ℓ x) → ∀ T : Finset (Fin N),
    ∑ i ∈ T, ‖rowD (crField θ₀ θ₁ ψ B ℓ τ R S) x i‖ ^ 2 ≤ C * ((T.card : ℝ) + (offHex ℓ S x).card) := by
  classical
  obtain ⟨d,A,_,ha,h⟩ := row_uniform hl ht ht' hR hm hθ hc Cψ
  obtain ⟨K,hk,hK⟩ := patch_occupancy hl d
  refine ⟨2 * A ^ 2 * (1+K), by positivity, ?_⟩
  intro S ψ hw N x hi T
  let E := fun i => rowD (crField θ₀ θ₁ ψ B ℓ τ R S) x i
  let W := T.filter fun i => E i ≠ 0
  have htW : W ⊆ T := Finset.filter_subset _ _
  have hs : Separated (8/10 * ℓ) x W :=
    fun _ h1 _ _ h2 => row_separated hl ht ht' hθ hi (Finset.mem_filter.mp h1).2 _ h2
  have hx := hK S N x hi W hs
  have he : ∑ i ∈ T, ‖E i‖ ^ 2 = ∑ i ∈ W, ‖E i‖ ^ 2 := by
    refine (Finset.sum_subset htW fun i hii hn => ?_).symm
    have hz : E i = 0 := by_contra fun he => hn (Finset.mem_filter.mpr ⟨hii,he⟩)
    rw [hz,norm_zero]; norm_num
  change ∑ i ∈ T, ‖E i‖ ^ 2 ≤ _
  rw [he]
  refine le_trans (b := ∑ i ∈ W, 2 * A ^ 2 * (1 + ((nearTags hl S x (x i) d).card : ℝ))) ?_ ?_
  · refine Finset.sum_le_sum fun i _ => ?_
    refine (pow_le_pow_left₀ (norm_nonneg _) (h _ _ hw N x hi i) 2).trans ?_
    rw [mul_pow, mul_assoc 2, mul_left_comm]
    let m := ((nearTags hl S x (x i) d).card : ℝ)
    have h0 : 0 ≤ m := Nat.cast_nonneg _
    have h1 : (1 + √m) ^ 2 ≤ 2 * (1 + m) := by nlinarith [Real.sq_sqrt h0, sq_nonneg (1 - √m)]
    linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg A)]
  · rw [← Finset.mul_sum, mul_assoc (2 * A ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have ht0 : (W.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_le_card htW
    linarith [mul_le_mul_of_nonneg_left ht0 hk, Nat.cast_nonneg (α := ℝ) (offHex ℓ S x).card]

theorem pointwise_traces (hl : 0 < ℓ) (ht : 0 < τ) (ht' : τ ≤ 1/100) (hR : 1 ≤ R)
    (hm : ∑ v ∈ patSet R, fieldKer B v = 0) (hk : ∑ v ∈ patSet R, fieldKer B v ^ 2 ≤ 1)
    (hθ : Cutoffs θ₀ θ₁)
    (hc : ∀ Y z Φ, IsPattern ℓ τ R Y z Φ → patField θ₀ θ₁ B ℓ τ R Y z = patVal θ₀ θ₁ B ℓ τ R Y Φ)
    (Cψ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S ψ, WallCut ℓ Cψ S ψ → ∀ N (x : Mob N),
    Function.Injective (atTag (S := S) ℓ x) →
      let ξ : Mob N → Mob N := crField θ₀ θ₁ ψ B ℓ τ R S
      let cost := C * (((offPatch ℓ τ R S x).card : ℝ) + (offHex ℓ S x).card)
      2 * fieldKer B 0 * N - cost ≤ divg ξ x ∧ traceSq ξ x ≤ 2 * N + cost := by
  obtain ⟨A,ha,h⟩ := derivative_cost hl ht ht' hR hm hθ hc Cψ
  let b := 2 * fieldKer B 0
  have hb := abs_nonneg b
  refine ⟨|b|+1+4*A, add_nonneg (add_nonneg hb zero_le_one) (by positivity), ?_⟩
  intro S ψ hw N x hi
  obtain ⟨F,hF,he⟩ := smooth_extension hl ht ht' hθ hw hc N
  have hf := (hF.smooth.differentiable (by simp) x).congr_of_eventuallyEq (he x hi)
  let T := offPatch ℓ τ R S x
  obtain ⟨h1,h2⟩ := row_estimate hf T b
    (fun i h => clear_rows hl ht hθ hw hc hk hi (not_not.mp (mt mem_offPatch.mpr h)))
  have h3 := h S ψ hw N x hi T
  have h4 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ (offHex ℓ S x).card := Nat.cast_nonneg _
  dsimp only
  change b * (N : ℝ) - (|b| + 1 + 4 * A) * ((T.card : ℝ) + (offHex ℓ S x).card) ≤ _ ∧ _
  constructor
  · linarith only [h1,h3,h5,mul_nonneg hb h5,mul_nonneg ha (add_nonneg h4 h5)]
  · linarith only [h2,h3,add_nonneg h4 h5,mul_nonneg hb (add_nonneg h4 h5)]

end LJ.Low
