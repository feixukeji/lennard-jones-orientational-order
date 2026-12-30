import LJLocal.StatementPer

/-!
# Theorems 1.4 and 1.5 with the explicit constants of the paper: statements
-/

namespace LJ.Local

open LJ

/-- `ν = ⌈2(R + a)/(√3 a)⌉`. -/
noncomputable def nuR (R : ℝ) : ℕ := ⌈2 * (R + aLJ) / (Real.sqrt 3 * aLJ)⌉₊

/-- `τ = min {1/50, ε/(11 a ν²)}`. -/
noncomputable def tauR (R ε : ℝ) : ℝ := min (1 / 50) (ε / (11 * aLJ * (nuR R : ℝ) ^ 2))

/-- The constant of Theorem 1.4 for `(12,6)`. -/
noncomputable def Creg (R ε : ℝ) : ℝ :=
  (1 + (1 + 2.1 * (nuR R : ℝ)) ^ 2) * (4.01e7 + 3 * (tauR R ε ^ 2)⁻¹)

/-- Theorem 1.4 for `(12,6)`: at most `C(R, ε) δ(X)` points of `X` are `(R, ε)`-defective. -/
def LocalOrderExplicit : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε → ε ≤ aLJ / 4 → ∀ (N : ℕ) (x : Fin N → Plane),
    Function.Injective x → (nBad R ε x : ℝ) ≤ Creg R ε * excess x

/-- The same for periodic configurations. -/
def LocalOrderPeriodicExplicit : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε → ε ≤ aLJ / 4 → ∀ (N : ℕ) (b1 b2 : ℤ × ℤ),
    b1.1 * b2.2 - b1.2 * b2.1 ≠ 0 → ∀ x : Fin N → Plane, Function.Injective (lifted b1 b2 x) →
      (Nat.card {i : Fin N // ¬ Good R ε (lifted b1 b2 x) (i, 0)} : ℝ) ≤
        Creg R ε * perExcess b1 b2 x

/-- Theorem 1.5 for `(12,6)`, lower bound with its constant. -/
def SurfaceEnergyExplicit : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ x : Fin N → Plane, Function.Injective x →
    7.8e-9 * Real.sqrt N ≤ excess x

end LJ.Local
