import LJLow.CrHessianBound

/-! # Lemma 11.1 for the frozen law and the pattern field -/

open MeasureTheory Filter Set Topology
namespace LJ.Low
open LJ LowStatement

variable {m n ℓ β : ℝ} {S : Finset Site} {N : ℕ}

lemma score_delta {Λ : Set Plane} {U A : Mob N → ℝ} (h : ScoreMoments β Λ U A) (c : ℝ) :
    mean β Λ U (fun x => A x * (U x - c)) =
      mean β Λ U (fun x => (U x - mean β Λ U U) * A x) := by
  let k := mean β Λ U U - c
  have he : (fun x => A x * (U x - c) * Real.exp (-β * U x)) =
      (fun x => (U x - mean β Λ U U) * A x * Real.exp (-β * U x) +
        k * (A x * Real.exp (-β * U x))) := by funext x; unfold k; ring
  have hz := h.zero
  unfold mean at hz ⊢
  rw [he,integral_add h.mixed (h.first.const_mul _), integral_const_mul,add_div,mul_div_assoc,hz,mul_zero,add_zero]
  rfl

/-- All identities use the original energy and field. A smooth representative
on labelled configurations suffices, even if the field is redefined on
the collision set. -/
def FrozenIdentities (m n ℓ β : ℝ) (S : Finset Site) {N : ℕ} (ξ : Mob N → Mob N) : Prop :=
  let Λ := voronoiUnion ℓ S
  let U : Mob N → ℝ := frozenEnergy m n ℓ S
  let δ := fun x => U x - crystalEnergy m n ℓ S
  let A := crA β U ξ
  let W := fun x => β * δ x - 1/2 * A x
  let H := fun x => frozenPairHess m n ℓ S x (ξ x)
  let avg := mean β Λ U
  ScoreMoments β Λ U A ∧
  IntegrableOn (fun x => W x ^ 2 * Real.exp (-β * U x)) (confs Λ N) ∧
  IntegrableOn (fun x => H x * Real.exp (-β * U x)) (confs Λ N) ∧
  avg A = 0 ∧
  β * avg (fun x => A x * δ x) = avg (divg ξ) ∧
  avg (fun x => A x ^ 2) = avg (traceSq ξ) + β * avg H ∧
  avg (divg ξ) ^ 2 ≤ β ^ 2 * variance β Λ U * (avg (traceSq ξ) + β * avg H) ∧
  varOf β Λ U W = β ^ 2 * variance β Λ U - avg (divg ξ) + avg (fun x => A x ^ 2) / 4

theorem frozen_identities (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ)
    (E : FrozenLaw m n ℓ β S N) {F ξ : Mob N → Mob N}
    (hF : SmoothField ℓ S F) (he : ∀ x ∈ distinctTags ℓ S N, ξ =ᶠ[𝓝 x] F) :
    FrozenIdentities m n ℓ β S ξ := by
  let U : Mob N → ℝ := frozenEnergy m n ℓ S
  let H := fun x => frozenPairHess m n ℓ S x (ξ x)
  let Λ := voronoiUnion ℓ S
  have eq : fieldHess U ξ =ᵐ[volume.restrict (confs Λ N)] H := by
    filter_upwards [ae_restrict_mem E.ens.measBox,ae_restrict_of_ae ae_injective] with x hx hi
    exact frozenHess_pairs hn hm hl hx hi _
  have hH : IntegrableOn (fun x => H x * Real.exp (-β * U x)) (confs Λ N) := by
    refine (E.hessian_integrable hF he).congr ?_
    filter_upwards [eq] with x hx
    exact congrArg (· * Real.exp (-β * U x)) hx
  have h1 := E.moments hF he
  have h2 := E.covariance hF he
  have h3 := E.score_square hF he
  rw [E.avg_congr eq] at h3
  obtain ⟨hc,hv⟩ := score_identities E.ens E.hb h1 h2 h3
  rw [← h3] at hv
  refine ⟨h1,score_second E.ens E.hb h1 _,hH,h1.zero,?_,h3,hc,hv⟩
  rw [score_delta h1]
  exact h2

/-- In particular no moment or regularity assumptions on the actual
pattern field need to be added to the hypotheses of Corollary 11.7. -/
theorem pattern_identities (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ)
    (ha : ℓ ≤ Gen.spacing m n) (B : Finset Site) (hB : ∀ v ∈ B, rot60 v ∈ B)
    (R : ℕ) (hR : 1 ≤ R) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ θ₀ θ₁, Cutoffs θ₀ θ₁ →
    ∀ β : ℝ, 0 < β → ∀ S : Finset Site, S.Nonempty → ∀ Cψ ψ, WallCut ℓ Cψ S ψ →
      FrozenIdentities m n ℓ β S (N := S.card) (crField θ₀ θ₁ ψ B ℓ τ R S) := by
  obtain ⟨t,ht,hc⟩ := patternChoice hR
  refine ⟨min t (1/100),lt_min ht (by norm_num),?_⟩
  intro τ hτ h θ₀ θ₁ hθ β hb S hS Cψ ψ hψ
  obtain ⟨F,hF,he⟩ := smooth_extension hl hτ (le_min_iff.mp h).2 hθ hψ
    (hc ℓ τ hl hτ (le_min_iff.mp h).1 B hB θ₀ θ₁) S.card
  exact frozen_identities hn hm hl (frozenLaw hn hm hl ha hb hS) hF he

end LJ.Low
