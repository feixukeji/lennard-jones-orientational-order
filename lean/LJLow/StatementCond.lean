import LJLow.StatementShapes
import LJLow.StatementGibbs

/-!
# Theorem 16.2: from the estimate `(U)` to the phase transition, statements

`CondSlopes` is the part of the theorem on the pressure: if `(U)_{K,γ}` holds at `(β, μ)`, then the one-sided derivatives of the
pressure avoid the interval `(ε₁, (1 - ε₁) ρ₀)`; the critical chemical potential `μ_c(β)` is in the window, and if `(U)_{K,γ}` holds
at `(β, μ_c(β))`, then the pressure has a kink at `μ_c(β)`: the density jumps from at most `ε₁` to at least `(1 - ε₁) ρ₀`.

`CondGibbs` is the part on extremal tempered Gibbs states.  As in Corollary 1.5, translation invariance (Richthammer's theorem) is a
hypothesis.

The paper assumes `K ≥ 10`; `K ≥ 1` is sufficient for this theorem.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LJ.LowStatement

open LJ LJ.Local

/-- `∂⁻p/∂μ`. -/
noncomputable def slopeL (n β μ : ℝ) : ℝ := derivWithin (pressure 12 n β) (Iio μ) μ

/-- `∂⁺p/∂μ`. -/
noncomputable def slopeR (n β μ : ℝ) : ℝ := derivWithin (pressure 12 n β) (Ioi μ) μ

/-- `μ_c(β) = inf {μ : ∂⁺p(β, μ) ≥ ρ₀/2}`. -/
noncomputable def muCrit (n β : ℝ) : ℝ := sInf {μ | rhoGround 12 n / 2 ≤ slopeR n β μ}

/-- The jump of the density at `μ`: `∂⁻p ≤ ε₁` and `(1 - ε₁) ρ₀ ≤ ∂⁺p ≤ (1 + ε₁) ρ₀`.  The one-sided derivatives exist. -/
def Jump (n β ε₁ μ : ℝ) : Prop :=
  DifferentiableWithinAt ℝ (pressure 12 n β) (Iio μ) μ ∧ DifferentiableWithinAt ℝ (pressure 12 n β) (Ioi μ) μ ∧
    slopeL n β μ ≤ ε₁ ∧ (1 - ε₁) * rhoGround 12 n ≤ slopeR n β μ ∧ slopeR n β μ ≤ (1 + ε₁) * rhoGround 12 n

/-- **Theorem 16.2** for the pressure. -/
def CondSlopes : Prop := ∀ (n γ ε₁ : ℝ) (K M : ℕ), 3 < n → n < 12 → GoodCells n M → 1 ≤ K → 0 < γ → 0 < ε₁ → ε₁ < 1 / 4 →
  ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    (∀ μ : ℝ, μ ≤ muStar 12 n β + 1 / β → HypU n β μ K M γ →
      (slopeL n β μ ≤ ε₁ ∨ (1 - ε₁) * rhoGround 12 n ≤ slopeL n β μ) ∧ (slopeR n β μ ≤ ε₁ ∨ (1 - ε₁) * rhoGround 12 n ≤ slopeR n β μ)) ∧
    |muCrit n β - muStar 12 n β| ≤ 1 / β ∧
    (HypU n β (muCrit n β) K M γ → Jump n β ε₁ (muCrit n β))

/-- An extremal tempered Gibbs state: it is not a proper mixture of two different tempered Gibbs states. -/
def ExtremalGibbs (m n β μ : ℝ) (P : Measure Config) : Prop :=
  GibbsState m n β μ P ∧ ∀ (P₁ P₂ : Measure Config) (t : ℝ), GibbsState m n β μ P₁ → GibbsState m n β μ P₂ → 0 < t → t < 1 →
    P = ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂ → P₁ = P ∧ P₂ = P

/-- **Theorem 16.2 (i)**: the density of an extremal tempered Gibbs state is in `[0, ε₁] ∪ [(1 - ε₁) ρ₀, ∞)` if `(U)` holds. -/
def CondGibbs : Prop := ∀ (n γ ε₁ : ℝ) (K M : ℕ), 3 < n → n < 12 → GoodCells n M → 1 ≤ K → 0 < γ → 0 < ε₁ → ε₁ < 1 / 4 →
  ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ μ : ℝ, μ ≤ muStar 12 n β + 1 / β → HypU n β μ K M γ →
    ∀ P : Measure Config, ExtremalGibbs 12 n β μ P → Stationary P →
      density P ≤ ENNReal.ofReal ε₁ ∨ ENNReal.ofReal ((1 - ε₁) * rhoGround 12 n) ≤ density P

end LJ.LowStatement
