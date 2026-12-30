import LJLow.CrMoments

/-!
# Section 11. A moment reduction for Corollary 11.7

The score is the actual differential expression crA of StatementCrit.
CrComparison proves the mixed estimate and reduces the second moment
estimate to a bound on the mean Hessian.
-/

open MeasureTheory Set Filter Topology

namespace LJ.LowStatement
open LJ

def FieldMoments : Prop :=
  ∀ m n ℓ : ℝ, 2 < n → n < m → 0 < ℓ → ℓ ≤ Gen.spacing m n → ∀ η : ℝ, 0 < η →
  ∃ B : Finset (ℤ × ℤ), B.Nonempty ∧ (∀ v ∈ B, rot60 v ∈ B) ∧
  ∀ R : ℕ, 2 ≤ R → (∀ v, fieldKer B v ≠ 0 → hexLen v ≤ R - 1) →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ θ₀ θ₁ : ℝ → ℝ, Cutoffs θ₀ θ₁ → ∀ Cψ : ℝ, ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∃ r C : ℝ, 0 ≤ C ∧ ∀ S : Finset (ℤ × ℤ), S.Nonempty →
    ∀ ψ, WallCut ℓ Cψ S ψ →
      let U : (Fin S.card → Plane) → ℝ := frozenEnergy m n ℓ S
      let A := crA β U (crField θ₀ θ₁ ψ B ℓ τ R S)
      let Λ := voronoiUnion ℓ S
      Low.ScoreMoments β Λ U A ∧
      (2 - η) * S.card - C * (boundary ℓ r S).card ≤
        β * mean β Λ U (fun x => (U x - mean β Λ U U) * A x) ∧
      mean β Λ U (fun x => A x ^ 2) ≤ 4 * ((1 + η) * S.card + C * (boundary ℓ r S).card)

end LJ.LowStatement

namespace LJ.Low
open LJ LowStatement

theorem criterion_of_fieldMoments (hf : FieldMoments) : Criterion := by
  intro m n ℓ hn hm hℓ ha η hη
  obtain ⟨B, hB, hr, h⟩ := hf m n ℓ hn hm hℓ ha _ (half_pos hη)
  refine ⟨B, hB, hr, fun R hR hker => ?_⟩
  obtain ⟨τ₁, ht₁, h1⟩ := h R hR hker
  obtain ⟨τ₂, ht₂, h2⟩ := patternChoice (R := R) (by omega)
  refine ⟨min τ₁ τ₂, lt_min ht₁ ht₂, fun τ ht hτ θ₀ θ₁ hθ =>
    ⟨h2 ℓ τ hℓ ht (le_min_iff.mp hτ).2 B hr θ₀ θ₁, fun Cψ => ?_⟩⟩
  obtain ⟨β₀, hb, h3⟩ := h1 τ ht (le_min_iff.mp hτ).1 θ₀ θ₁ hθ Cψ
  refine ⟨β₀, hb, fun β hβ => ?_⟩
  obtain ⟨r, C, hC, h4⟩ := h3 β hβ
  refine ⟨r, 2 * C, fun S hS ψ hψ => ?_⟩
  have E : Ens (voronoiUnion ℓ S) (N := S.card) (frozenEnergy m n ℓ S) (crystalEnergy m n ℓ S) :=
    frozen_ens hn hm hℓ S ha hS (frozenBox_voronoi hℓ S)
  obtain ⟨hi, hD, hA⟩ := h4 S hS ψ hψ
  have hx := score_bounds E (hb.trans_le hβ) hi (η := η)
    (d := C * (boundary ℓ r S).card) hD hA hη.le (by positivity)
  rw [← mul_assoc 2 C] at hx
  exact hx

end LJ.Low
