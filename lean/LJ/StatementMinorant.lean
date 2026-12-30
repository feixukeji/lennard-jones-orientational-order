import LJ.Statement
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Sharp minorants: statements

`SharpMinorant` is Theorem 1.2 of the paper for `(m, n) = (12, 6)`; `PureMinorant` is
Proposition 4.3 (the pure power `r⁻¹²` on the unit triangular lattice).

The Fourier transform is Mathlib's, `𝓕 h ξ = ∫ e^{-2πi⟨x, ξ⟩} h(x) dx`.  The paper writes
`k = 2πξ`; with `k₁ = 4π / (√3 a)` one has `|k|² / k₁² = (3/4) a² |ξ|²`, and the paper's
`A₂* \ 0` consists of the `2πξ` with `ξ ≠ 0` and `⟨ξ, v⟩ ∈ ℤ` for all `v ∈ A₂`.
-/

open MeasureTheory
open scoped FourierTransform

namespace LJ

/-- A radial function that is continuous, integrable, and has an integrable nonnegative Fourier
transform. -/
structure IsPosDefRadial (H : Plane → ℝ) : Prop where
  radial : ∀ x y : Plane, ‖x‖ = ‖y‖ → H x = H y
  continuous : Continuous H
  integrable : Integrable H
  integrable_fourier : Integrable (𝓕 (fun x => (H x : ℂ)))
  fourier_nonneg : ∀ ξ : Plane, ∃ r : ℝ, 0 ≤ r ∧ 𝓕 (fun x => (H x : ℂ)) ξ = (r : ℂ)

/-- The sharp minorant of the `(12,6)` potential. -/
def SharpMinorant : Prop :=
  ∃ H : Plane → ℝ, IsPosDefRadial H ∧
    (∀ x, x ≠ 0 → H x ≤ V ‖x‖) ∧
    H 0 = -2 * eTri ∧ 𝓕 (fun x => (H x : ℂ)) 0 = 0 ∧
    (∃ C : ℝ, ∀ x, |H x| ≤ C * ((1 + ‖x‖) ^ 6)⁻¹) ∧
    (∀ x, x ≠ 0 → H x = V ‖x‖ → ∃ n : ℕ, ‖x‖ ^ 2 / aLJ ^ 2 = n) ∧
    (∀ ξ, 𝓕 (fun x => (H x : ℂ)) ξ = 0 → ∃ n : ℕ, 3 / 4 * aLJ ^ 2 * ‖ξ‖ ^ 2 = n)

/-- The sharp minorant of `r⁻¹²` for the unit triangular lattice. -/
def PureMinorant : Prop :=
  ∃ H : Plane → ℝ, IsPosDefRadial H ∧
    (∀ x, x ≠ 0 → H x ≤ (‖x‖ ^ 12)⁻¹) ∧
    (∃ C : ℝ, ∀ x, |H x| ≤ C * ((1 + ‖x‖) ^ 12)⁻¹) ∧
    (∀ p : ℤ × ℤ, p ≠ 0 → H (triPoint 1 p) = (‖triPoint 1 p‖ ^ 12)⁻¹) ∧
    (∀ ξ : Plane, ξ ≠ 0 → (∀ p : ℤ × ℤ, ∃ n : ℤ, inner ℝ ξ (triPoint 1 p) = (n : ℝ)) →
      𝓕 (fun x => (H x : ℂ)) ξ = 0) ∧
    H 0 = 5 * zetaA2 12 ∧
    𝓕 (fun x => (H x : ℂ)) 0 = ((Real.sqrt 3 / 2 * (6 * zetaA2 12) : ℝ) : ℂ)

end LJ
