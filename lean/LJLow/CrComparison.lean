import LJLow.CrUniform
import LJLow.CrReduction

/-!
# Corollary 11.7. Reduction to the sharp Hessian estimate alone

The first and mixed moments, integrability of the squared observable and
the trace error are derived here from the frozen model. The only remaining
input to this implication is an upper estimate on the mean Hessian.
-/

open MeasureTheory Set Filter Topology

namespace LJ.LowStatement
open LJ Low

/-- Expected Hessian target for the chosen high-pass kernel. -/
def HessianEstimate : Prop := ∀ m n ℓ : ℝ, 2 < n → n < m → 0 < ℓ → ℓ ≤ Gen.spacing m n →
  ∀ B : Finset Site, B.Nonempty → (∀ v ∈ B, rot60 v ∈ B) →
  ∀ R : ℕ, 2 ≤ R → (∀ v, fieldKer B v ≠ 0 → hexLen v ≤ R - 1) →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ θ₀ θ₁ : ℝ → ℝ, Cutoffs θ₀ θ₁ → ∀ Cψ ε : ℝ, 0 < ε →
    ∀ᶠ β : ℝ in atTop, ∃ r C : ℝ, 0 ≤ C ∧ ∀ S : Finset Site, S.Nonempty →
    ∀ ψ, WallCut ℓ Cψ S ψ →
      let U : Mob S.card → ℝ := frozenEnergy m n ℓ S
      let ξ : Mob S.card → Mob S.card := crField θ₀ θ₁ ψ B ℓ τ R S
      β * mean β (voronoiUnion ℓ S) U (fieldHess U ξ) ≤
        (2 + ε) * S.card + C * (boundary ℓ r S).card

/-- The mixed moment, the trace estimate and the exact second moment
identity at the quantifiers of the corollary. -/
def ScoreComparison : Prop := ∀ m n ℓ : ℝ, 2 < n → n < m → 0 < ℓ → ℓ ≤ Gen.spacing m n →
  ∀ η : ℝ, 0 < η → ∃ B : Finset Site, B.Nonempty ∧ (∀ v ∈ B, rot60 v ∈ B) ∧
  ∀ R : ℕ, 2 ≤ R → (∀ v, fieldKer B v ≠ 0 → hexLen v ≤ R - 1) →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ θ₀ θ₁ : ℝ → ℝ, Cutoffs θ₀ θ₁ → ∀ Cψ : ℝ,
    ∀ᶠ β : ℝ in atTop, ∃ r C : ℝ, 0 ≤ C ∧ ∀ S : Finset Site, S.Nonempty →
    ∀ ψ, WallCut ℓ Cψ S ψ →
      let U : Mob S.card → ℝ := frozenEnergy m n ℓ S
      let ξ : Mob S.card → Mob S.card := crField θ₀ θ₁ ψ B ℓ τ R S
      let A := crA β U ξ
      let Λ := voronoiUnion ℓ S
      let avg := mean β Λ U
      ScoreMoments β Λ U A ∧
      (2 - η) * S.card - C * (boundary ℓ r S).card ≤ β * avg (fun x => (U x - avg U) * A x) ∧
      avg (traceSq ξ) ≤ (2 + η) * S.card + C * (boundary ℓ r S).card ∧
      avg (fun x => A x ^ 2) = avg (traceSq ξ) + β * avg (fieldHess U ξ)

end LJ.LowStatement

namespace LJ.Low
open LJ LowStatement

theorem scoreComparison : ScoreComparison := by
  intro m n ℓ hn hm hl ha η hη
  obtain ⟨B,hB,hr,hk₀,_⟩ := kernel_choice (show 0 < η / 4 by positivity)
  refine ⟨B,hB,hr,fun R hR hs => ?_⟩
  have hR1 : 1 ≤ R := by omega
  obtain ⟨_,hk,hz,_⟩ := kernel_estimates hB hr hs
  obtain ⟨t,ht,hc⟩ := patternChoice hR1
  refine ⟨min t (1/100),lt_min ht (by norm_num),?_⟩
  intro τ hτ hu θ₀ θ₁ hθ Cψ
  obtain ⟨h1,h2⟩ := le_min_iff.mp hu
  have h3 := hc ℓ τ hl hτ h1 B hr θ₀ θ₁
  filter_upwards [eventually_gt_atTop 0, uniform_traces hn hm hl ha hτ h2 hR1 hz hk hθ h3 Cψ (half_pos hη)]
    with β hb hv
  obtain ⟨r,C,hC,h4⟩ := hv
  refine ⟨r,C,hC,fun S hS ψ hw => ?_⟩
  obtain ⟨F,hF,he⟩ := smooth_extension hl hτ h2 hθ hw h3 S.card
  have E := frozenLaw hn hm hl ha hb hS
  obtain ⟨hd,ht'⟩ := h4 S hS ψ hw
  refine ⟨E.moments hF he, ?_, ?_, E.score_square hF he⟩
  · rw [E.covariance hF he]
    exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) le_rfl) hd
  · exact ht'.trans (add_le_add_left (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) _)

theorem fieldMoments_of_hessian (hh : HessianEstimate) : FieldMoments := by
  intro m n ℓ hn hm hl ha η hη
  obtain ⟨B,hB,hrot,h⟩ := scoreComparison m n ℓ hn hm hl ha η hη
  refine ⟨B,hB,hrot,fun R hR hker => ?_⟩
  obtain ⟨t,ht,h₁⟩ := h R hR hker
  obtain ⟨t',ht',h₂⟩ := hh m n ℓ hn hm hl ha B hB hrot R hR hker
  refine ⟨min t t',lt_min ht ht',?_⟩
  intro τ hτ hu θ₀ θ₁ hθ Cψ
  obtain ⟨h1,h2⟩ := le_min_iff.mp hu
  have he := (h₁ τ hτ h1 θ₀ θ₁ hθ Cψ).and (h₂ τ hτ h2 θ₀ θ₁ hθ Cψ η hη)
  obtain ⟨β₀,hβ₀⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and he)
  refine ⟨β₀,(hβ₀ _ le_rfl).1,fun β hβ => ?_⟩
  obtain ⟨_,⟨r,C,hC,h3⟩,r',C',hC',h4⟩ := hβ₀ β hβ
  refine ⟨max r r',C+C',by positivity,fun S hS ψ hw => ?_⟩
  obtain ⟨h5,h6,h7,h8⟩ := h3 S hS ψ hw
  have h9 := h4 S hS ψ hw
  have h10 := mul_le_mul_of_nonneg_left (boundary_mono ℓ (le_max_left r r') S) hC
  have h11 := mul_le_mul_of_nonneg_left (boundary_mono ℓ (le_max_right r r') S) hC'
  have h12 := mul_nonneg hC' (Nat.cast_nonneg (boundary ℓ (max r r') S).card : (0:ℝ) ≤ _)
  have h13 := mul_nonneg hC (Nat.cast_nonneg (boundary ℓ (max r r') S).card : (0:ℝ) ≤ _)
  refine ⟨h5,?_,?_⟩
  · linarith only [h6,h10,h12]
  · dsimp only at h9
    linarith only [h7,h8,h9,h10,h11,h12,h13,mul_nonneg hη.le (Nat.cast_nonneg S.card : (0 : ℝ) ≤ _)]

theorem criterion_of_hessian (hh : HessianEstimate) : Criterion :=
  criterion_of_fieldMoments (fieldMoments_of_hessian hh)

end LJ.Low
