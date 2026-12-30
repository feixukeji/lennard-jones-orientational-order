import LJLow.StatementThermo
import LJLocal.StatementHard

/-!
# Theorem 1.3: hard walls, statement

`N` particles in a compact convex set `Λ_N` of area `N/ρ` and perimeter at most `k √N` (`LJ.Local.HardBox`), with the energy
`∑_{i<j} V(x_i - x_j)` (`Gen.energy`).
-/

open MeasureTheory Set Filter Topology

namespace LJ.LowStatement

open LJ Local

/-- `ℓ = min {a, (2/(√3 ρ))^{1/2}}`, so that `ρ_ℓ = max(ρ, ρ₀)`. -/
noncomputable def wallSpacing (m n ρ : ℝ) : ℝ := min (Gen.spacing m n) (√(2 / (√3 * ρ)))

/-- **Theorem 1.3**, hard walls.  `Gen.latEnergy m n ℓ` is `e_ℓ`. -/
def HardWallEquipartition : Prop := ∀ m n ρ k : ℝ, 2 < n → n < m → 0 < ρ → 0 < k →
  ∀ Λ : ℕ → Set Plane, (∀ N, 1 ≤ N → HardBox ρ k N (Λ N)) →
    IterLim (fun β N => (freeEnergy β (Λ N) (N := N) (Gen.energy m n) - N * Gen.latEnergy m n (wallSpacing m n ρ) -
      N * (1 / β) * Real.log β - N * (1 / β) * harmConst m n (wallSpacing m n ρ)) / (N * (1 / β))) ∧
    IterLim (fun β N => (mean β (Λ N) (N := N) (Gen.energy m n) (Gen.energy m n) -
      N * Gen.latEnergy m n (wallSpacing m n ρ)) / (N * (1 / β)) - 1)

end LJ.LowStatement