import LJ.StatementMinorant
import LJLocal.StatementGen

/-!
# All exponents: statements about minorants

Theorem 1.2 for the potentials `V m n`, `2 < n < m` real, and the corollary on the pure powers
`|x|^{-2q}`, `q > 1`.  Conventions for the Fourier transform are those of `LJ/StatementMinorant.lean`.
-/

open MeasureTheory
open scoped FourierTransform

namespace LJ.Gen

open LJ

/-- The properties of the function `h` in Theorem 1.2. -/
def IsSharpMinorant (m n : ℝ) (H : Plane → ℝ) : Prop :=
  IsPosDefRadial H ∧
    (∀ x, x ≠ 0 → H x ≤ V m n ‖x‖) ∧
    H 0 = -2 * e m n ∧ 𝓕 (fun x => (H x : ℂ)) 0 = 0 ∧
    (∃ C : ℝ, ∀ x, |H x| ≤ C * (1 + ‖x‖) ^ (-n)) ∧
    (∀ x, x ≠ 0 → H x = V m n ‖x‖ → ∃ k : ℕ, ‖x‖ ^ 2 / spacing m n ^ 2 = k) ∧
    (∀ ξ, 𝓕 (fun x => (H x : ℂ)) ξ = 0 → ∃ k : ℕ, 3 / 4 * spacing m n ^ 2 * ‖ξ‖ ^ 2 = k)

/-- Theorem 1.2. -/
def SharpMinorants : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∃ H : Plane → ℝ, IsSharpMinorant m n H

/-- The corollary on pure powers, for the unit triangular lattice `A₂`. -/
def PureMinorants : Prop :=
  ∀ q : ℝ, 1 < q → ∃ H : Plane → ℝ, IsPosDefRadial H ∧
    (∀ x, x ≠ 0 → H x ≤ ‖x‖ ^ (-(2 * q))) ∧
    (∃ C : ℝ, ∀ x, |H x| ≤ C * (1 + ‖x‖) ^ (-(2 * q))) ∧
    (∀ p : ℤ × ℤ, p ≠ 0 → H (triPoint 1 p) = ‖triPoint 1 p‖ ^ (-(2 * q))) ∧
    (∀ ξ : Plane, ξ ≠ 0 → (∀ p : ℤ × ℤ, ∃ k : ℤ, inner ℝ ξ (triPoint 1 p) = (k : ℝ)) →
      𝓕 (fun x => (H x : ℂ)) ξ = 0) ∧
    H 0 = (q - 1) * Z (2 * q) ∧
    𝓕 (fun x => (H x : ℂ)) 0 = ((Real.sqrt 3 / 2 * (q * Z (2 * q)) : ℝ) : ℂ)

end LJ.Gen
