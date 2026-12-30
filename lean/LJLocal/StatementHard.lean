import LJLocal.StatementExact
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Theorem 1.6 (b): hard walls, statement

`N` particles in a compact convex set `Λ` of area `N/ρ`, `ρ ≤ ρ₀ = 2/(√3 a²)`, whose perimeter,
the one-dimensional Hausdorff measure of the boundary, is at most `k √N`.
-/

open MeasureTheory

namespace LJ.Local

open LJ

/-- The container of the hard wall ensemble. -/
structure HardBox (ρ k : ℝ) (N : ℕ) (Λ : Set Plane) : Prop where
  compact : IsCompact Λ
  convex : Convex ℝ Λ
  area : volume Λ = ENNReal.ofReal (N / ρ)
  perimeter : μH[1] (frontier Λ) ≤ ENNReal.ofReal (k * √N)

/-- At most `c_m N` squares of side `a/2` meet the container. -/
noncomputable def cM (ρ k : ℝ) : ℝ :=
  4 * (aLJ ^ 2)⁻¹ * (ρ⁻¹ + k * aLJ / √2 + Real.pi * aLJ ^ 2 / 2)

/-- The constant `c_B`. -/
noncomputable def cB (ρ k : ℝ) : ℝ :=
  2 * Real.log (Real.exp 1 ^ 2 * (2 * 49 ^ 6 * 1.545) * 2400 * cM ρ k / Real.pi)

/-- Theorem 1.6 (b).  The expected proportion of `(R, ε)`-defective particles is at most
`C(R, ε) (c_B T + 2 (180 k + 70) N^{-1/2})`; if `N ≥ (5.9 k)²`, the expected excess is at most
`c_B N T + 2 (180 k + 70) √N`. -/
def CanonicalHardWall : Prop :=
  ∀ β : ℝ, 4e10 ≤ β → ∀ ρ k : ℝ, 0 < ρ → ρ ≤ 2 / (√3 * aLJ ^ 2) → ∀ N : ℕ, 1 ≤ N →
    ∀ Λ : Set Plane, HardBox ρ k N Λ →
      IsProbabilityMeasure (gibbs β Λ N) ∧
      ((5.9 * k) ^ 2 ≤ N → ∫⁻ x, ENNReal.ofReal (excess x) ∂(gibbs β Λ N) ≤
        ENNReal.ofReal (cB ρ k * N * (1 / β) + 2 * (180 * k + 70) * √N)) ∧
      ∀ R ε : ℝ, 0 < R → 0 < ε → ε ≤ aLJ / 4 →
        ∫⁻ x, ENNReal.ofReal ((nBad R ε x : ℝ) / N) ∂(gibbs β Λ N) ≤
          ENNReal.ofReal (Creg R ε * (cB ρ k * (1 / β) + 2 * (180 * k + 70) / √N))

/-- The term of order `N^{-1/2}` cannot be removed: every configuration of `N` points has at least
`√(N/10)` defective points if `R ≥ 1.3 a` and `ε ≤ a/201`. -/
def DefectsLower : Prop :=
  ∀ R ε : ℝ, 1.3 * aLJ ≤ R → ε ≤ aLJ / 201 → ∀ N : ℕ, 1 ≤ N → ∀ x : Fin N → Plane,
    √(N / 10) ≤ nBad R ε x

end LJ.Local
