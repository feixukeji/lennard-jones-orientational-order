import Statement

noncomputable section
open MeasureTheory LJ LJ.Local
namespace Orient

/-- Interface between §§9.2 and 9.3. Stationarity gives E N(D_s)/s² = E N(0).
Only the density lower bound is needed, including for tail restrictions. -/
structure SquareInput (m n β μ ℓ q ρ K : ℝ) : Prop where
  dense : ∀ P, Exp.IsGibbs m n β μ P → ρ ≤ ∫ S, N 0 S ∂P
  squares : ∃ P, Exp.IsGibbs m n β μ P ∧ ∀ s : ℕ, 0 < s →
    (∫ S, N 0 S ∂P) - (∫ S, ‖avg s (h ℓ q 0) S‖ ∂P) ≤ K / β

def TailStep : Prop :=
  ∀ {m n β μ ℓ q ρ K : ℝ}, 2 < n → n < m → 0 < β → 0 < ρ → 0 < K →
    8 * K / ρ ≤ β → SquareInput m n β μ ℓ q ρ K →
    ∃ P, Exp.IsGibbs m n β μ P ∧ Stationary P ∧ Order ℓ q β (4 * K / ρ) (ρ^2) P

end Orient
