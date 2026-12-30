import LJLow.StatementThermo

/-!
# Theorem 1.4: the pressure, statement

The grand canonical ensemble of particles with the energy `∑_{i<j} V(x_i - x_j)` in the squares `[0, L]²`.  The existence of the
limit and its convexity, for which the paper refers to the literature, are proved as well.
-/

open MeasureTheory Set Filter Topology

namespace LJ.LowStatement

open LJ

/-- The square `[0, L]²`. -/
def squareBox (L : ℝ) : Set Plane := {z | ∀ i, z i ∈ Icc (0 : ℝ) L}

/-- `Ξ_Λ(β, μ) = ∑_N e^{βμN} / N! ∫_{Λ^N} e^{-βE}`. -/
noncomputable def grandPartition (m n β μ : ℝ) (Λ : Set Plane) : ℝ :=
  ∑' N : ℕ, Real.exp (β * μ * N) * partition β Λ (N := N) (Gen.energy m n)

/-- `p(β, μ) = lim (β |Λ|)⁻¹ log Ξ_Λ(β, μ)` along squares. -/
noncomputable def pressure (m n β μ : ℝ) : ℝ :=
  limUnder atTop fun L : ℝ => Real.log (grandPartition m n β μ (squareBox L)) / (β * L ^ 2)

/-- `μ*(β) = e + T log β + T ϑ`. -/
noncomputable def muStar (m n β : ℝ) : ℝ := Gen.e m n + 1 / β * Real.log β + 1 / β * harmConst m n (Gen.spacing m n)

/-- `ρ₀`, the density of the lattice with the optimal spacing `a`. -/
noncomputable def rhoGround (m n : ℝ) : ℝ := 2 / (√3 * Gen.spacing m n ^ 2)

/-- The series for `Ξ_Λ` converges, the limit defining the pressure exists, and the pressure is convex in `μ`. -/
def PressureExists : Prop := ∀ m n β : ℝ, 2 < n → n < m → 0 < β →
  (∀ μ L : ℝ, 0 < L → Summable fun N : ℕ => Real.exp (β * μ * N) * partition β (squareBox L) (N := N) (Gen.energy m n)) ∧
  (∀ μ : ℝ, Tendsto (fun L : ℝ => Real.log (grandPartition m n β μ (squareBox L)) / (β * L ^ 2)) atTop (𝓝 (pressure m n β μ))) ∧
  ConvexOn ℝ univ (pressure m n β)

/-- **Theorem 1.4**, first part. -/
def PressureWindow : Prop := ∀ m n K₀ η : ℝ, 2 < n → n < m → 0 < K₀ → 0 < η → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
  ∀ μ : ℝ, |μ - muStar m n β| ≤ K₀ * (1 / β) →
    |pressure m n β μ - rhoGround m n * max (μ - muStar m n β) 0| ≤ η * (1 / β)

/-- **Theorem 1.4**, second part: the one-sided derivatives with respect to `μ` exist, and they are close to `0` below the window
and at least `ρ₀ - o(1)` above it. -/
def PressureSlopes : Prop := ∀ m n K₀ η ε : ℝ, 2 < n → n < m → 0 < K₀ → 0 < η → 0 < ε → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
  (∀ μ : ℝ, DifferentiableWithinAt ℝ (pressure m n β) (Ioi μ) μ ∧ DifferentiableWithinAt ℝ (pressure m n β) (Iio μ) μ) ∧
  (∀ μ : ℝ, μ ≤ muStar m n β - η * (1 / β) → derivWithin (pressure m n β) (Ioi μ) μ ≤ ε) ∧
  (∀ μ : ℝ, muStar m n β + η * (1 / β) ≤ μ → rhoGround m n - ε ≤ derivWithin (pressure m n β) (Iio μ) μ) ∧
  (∀ μ : ℝ, muStar m n β + η * (1 / β) ≤ μ → μ ≤ muStar m n β + K₀ * (1 / β) →
    |derivWithin (pressure m n β) (Ioi μ) μ - rhoGround m n| ≤ ε ∧ |derivWithin (pressure m n β) (Iio μ) μ - rhoGround m n| ≤ ε)

end LJ.LowStatement