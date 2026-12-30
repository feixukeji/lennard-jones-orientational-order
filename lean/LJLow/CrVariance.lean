import LJLow.CrIdentities

/-!
# Corollary 11.7 with the Hessian correction retained

The two estimates below are unconditional. Removing the signed term
(β E H − 2N)/4 for all positive tolerances is a further step.
-/

open MeasureTheory Set Filter Topology
namespace LJ.Low
open LJ LowStatement

theorem variance_with_hessian {m n ℓ : ℝ} (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ)
    (ha : ℓ ≤ Gen.spacing m n) {η : ℝ} (hη : 0 < η) :
    ∃ B : Finset Site, B.Nonempty ∧ (∀ v ∈ B, rot60 v ∈ B) ∧
    ∀ R : ℕ, 2 ≤ R → (∀ v, fieldKer B v ≠ 0 → hexLen v ≤ R - 1) →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ θ₀ θ₁ : ℝ → ℝ, Cutoffs θ₀ θ₁ →
    (∀ Y z Φ, IsPattern ℓ τ R Y z Φ → patField θ₀ θ₁ B ℓ τ R Y z = patVal θ₀ θ₁ B ℓ τ R Y Φ) ∧
    ∀ Cψ : ℝ, ∀ᶠ β : ℝ in atTop, ∃ r C : ℝ, 0 ≤ C ∧ ∀ S : Finset Site, S.Nonempty →
    ∀ ψ, WallCut ℓ Cψ S ψ →
      let Λ := voronoiUnion ℓ S
      let U : Mob S.card → ℝ := frozenEnergy m n ℓ S
      let ξ : Mob S.card → Mob S.card := crField θ₀ θ₁ ψ B ℓ τ R S
      let W := crW m n ℓ β B R τ θ₀ θ₁ S ψ
      let e := (β * mean β Λ U (fieldHess U ξ) - 2 * S.card) / 4
      IntegrableOn (fun x => W x ^ 2 * Real.exp (-β * U x)) (confs Λ S.card) ∧
      varOf β Λ U W ≤ β ^ 2 * variance β Λ U - (1 - η) * S.card + C * (boundary ℓ r S).card + e ∧
      β * √(variance β Λ U) ≤ √(varOf β Λ U W) + √((1 + η) * S.card + C * (boundary ℓ r S).card + e) := by
  obtain ⟨B,hB,hr,h⟩ := scoreComparison m n ℓ hn hm hl ha _ (half_pos hη)
  refine ⟨B,hB,hr,fun R hR hs => ?_⟩
  obtain ⟨t,ht,h1⟩ := h R hR hs
  obtain ⟨s,hp,h2⟩ := patternChoice (R := R) (by omega)
  refine ⟨min t s,lt_min ht hp,fun τ hτ hu θ₀ θ₁ hθ =>
    ⟨h2 ℓ τ hl hτ (le_min_iff.mp hu).2 B hr θ₀ θ₁,fun Cψ => ?_⟩⟩
  filter_upwards [eventually_gt_atTop 0,h1 τ hτ (le_min_iff.mp hu).1 θ₀ θ₁ hθ Cψ] with β hb hv
  obtain ⟨r,C,hC,h3⟩ := hv
  refine ⟨r,2*C,by positivity,fun S hS ψ hw => ?_⟩
  obtain ⟨hi,hD,hT,hH⟩ := h3 S hS ψ hw
  have E := (frozenLaw hn hm hl ha hb hS).ens
  obtain ⟨hcs,he⟩ := score_identities E hb hi rfl rfl
  let ξ : Mob S.card → Mob S.card := crField θ₀ θ₁ ψ B ℓ τ R S
  let U : Mob S.card → ℝ := frozenEnergy m n ℓ S
  have h0 : 0 ≤ mean β (voronoiUnion ℓ S) U (fun x => crA β U ξ x ^ 2) :=
    div_nonneg (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (E.integral_pos hb.le).le
  have h4 := mul_nonneg hη.le (Nat.cast_nonneg S.card : (0:ℝ) ≤ _)
  have h5 := mul_nonneg hC (Nat.cast_nonneg (boundary ℓ r S).card : (0:ℝ) ≤ _)
  refine ⟨score_second E hb hi _,?_,(score_triangle hb (E.evar_nonneg hb) h0 hcs he).trans
    (add_le_add_right (Real.sqrt_le_sqrt ?_) _)⟩
  · unfold crW
    linarith only [he,h4,h5,hD,hT,hH]
  · linarith only [h4,h5,hT,hH]

end LJ.Low
