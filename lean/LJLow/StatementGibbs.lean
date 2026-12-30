import LJLocal.StatementGibbs
import LJLow.StatementPressure

/-!
# Corollary 1.5: the density of Gibbs states, statement

Tempered Gibbs states for the potential with the exponents `(m, n)`.  The configurations `Config`, the Poisson expectation
`poissonInt`, the squares, Ruelle's tempered configurations `Tempered` and the density are those of `LJLocal/StatementGibbs.lean`, where the
potential was the one with the exponents `(12, 6)`.

The paper quotes the theorem of Richthammer that every tempered Gibbs state is translation invariant.  Here translation invariance is
a hypothesis (`Stationary P`).  No bound for the correlation functions is assumed.
-/

open MeasureTheory
open scoped ENNReal

namespace LJ.LowStatement

open LJ LJ.Local

/-- `W(X, ξ) = ∑_{x ∈ X, y ∈ ξ} V(x - y)`. -/
noncomputable def outerV (m n : ℝ) {N : ℕ} (x : Fin N → Plane) (ξ : Config) : ℝ :=
  ∑ i, ∑' y : ξ.1, Gen.V m n (dist (x i) y.1)

/-- The Boltzmann factor `e^{-β (E(X) + W(X, ξ) - μ #X)}`. -/
noncomputable def boltz (m n β μ : ℝ) (ξ : Config) {N : ℕ} (x : Fin N → Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-β * (Gen.energy m n x + outerV m n x ξ - μ * N)))

/-- The partition function in `Λ` with the configuration `ξ` outside, with respect to the Poisson process. -/
noncomputable def partOut (m n β μ : ℝ) (Λ : Set Plane) (ξ : Config) : ℝ≥0∞ :=
  poissonInt Λ fun _ x => boltz m n β μ ξ x

/-- Tempered Gibbs states at `(β, μ)`: probability measures on the locally finite configurations which give full mass to the tempered
configurations and satisfy the DLR equations in all squares. -/
structure GibbsState (m n β μ : ℝ) (P : Measure Config) : Prop where
  prob : IsProbabilityMeasure P
  tempered : ∀ᵐ S ∂P, Tempered S
  dlr : ∀ (z : Plane) (s : ℝ), 0 < s → ∀ f : Config → ℝ≥0∞, Measurable f →
    ∫⁻ S, f S ∂P = ∫⁻ S, (partOut m n β μ (Local.square z s) (S.out (Local.square z s)))⁻¹ *
      poissonInt (Local.square z s) (fun _ x => boltz m n β μ (S.out (Local.square z s)) x * f ((S.out (Local.square z s)).add x)) ∂P

/-- **Corollary 1.5**, for all exponents `2 < n < m`: the density of a translation invariant tempered Gibbs state is close to `0` for
`μ ≤ μ* - ηT`, and at least `ρ₀ - o(1)` for `μ ≥ μ* + ηT`, uniformly in the state and in `μ`. -/
def GibbsDensity : Prop := ∀ m n η ε : ℝ, 2 < n → n < m → 0 < η → 0 < ε → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
  ∀ (μ : ℝ) (P : Measure Config), GibbsState m n β μ P → Stationary P →
    (μ ≤ muStar m n β - η * (1 / β) → density P ≤ ENNReal.ofReal ε) ∧
    (muStar m n β + η * (1 / β) ≤ μ → ENNReal.ofReal (rhoGround m n - ε) ≤ density P)

end LJ.LowStatement