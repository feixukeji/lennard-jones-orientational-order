import LJLocal.Statement
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Positive temperature with periodic boundary conditions: statements

The period lattice is the sublattice of `a A₂` spanned by the integer vectors `b₁, b₂`; its
index `|det(b₁, b₂)|` equals the number `N` of particles (density of the optimal lattice).
-/

open MeasureTheory

namespace LJ.Local

open LJ

/-- `s₁ b₁ + s₂ b₂`. -/
def perShift (b1 b2 s : ℤ × ℤ) : ℤ × ℤ := s.1 • b1 + s.2 • b2

/-- All periodic images of a configuration. -/
noncomputable def lifted (b1 b2 : ℤ × ℤ) {N : ℕ} (x : Fin N → Plane)
    (q : Fin N × (ℤ × ℤ)) : Plane :=
  x q.1 + triPoint aLJ (perShift b1 b2 q.2)

/-- Energy per period.  The term `q = (i, 0)` vanishes since `V 0 = 0` in Lean. -/
noncomputable def perEnergy (b1 b2 : ℤ × ℤ) {N : ℕ} (x : Fin N → Plane) : ℝ :=
  (1 / 2) * ∑ i, ∑' q : Fin N × (ℤ × ℤ), V ‖x i - lifted b1 b2 x q‖

/-- Energy excess per period. -/
noncomputable def perExcess (b1 b2 : ℤ × ℤ) {N : ℕ} (x : Fin N → Plane) : ℝ :=
  perEnergy b1 b2 x - N * eTri

/-- The half open fundamental parallelogram of the period lattice. -/
def perCell (b1 b2 : ℤ × ℤ) : Set Plane :=
  {z | ∃ s t : ℝ, s ∈ Set.Ico (0 : ℝ) 1 ∧ t ∈ Set.Ico (0 : ℝ) 1 ∧
    z = s • triPoint aLJ b1 + t • triPoint aLJ b2}

/-- Unnormalised Gibbs measure on the torus. -/
noncomputable def perWeight (β : ℝ) (b1 b2 : ℤ × ℤ) (N : ℕ) : Measure (Fin N → Plane) :=
  (volume.restrict (Set.univ.pi fun _ : Fin N => perCell b1 b2)).withDensity
    fun x => ENNReal.ofReal (Real.exp (-β * perEnergy b1 b2 x))

noncomputable def perGibbs (β : ℝ) (b1 b2 : ℤ × ℤ) (N : ℕ) : Measure (Fin N → Plane) :=
  (perWeight β b1 b2 N Set.univ)⁻¹ • perWeight β b1 b2 N

/-- Deterministic form for periodic configurations. -/
def LocalOrderPeriodic : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (b1 b2 : ℤ × ℤ),
    b1.1 * b2.2 - b1.2 * b2.1 ≠ 0 → ∀ x : Fin N → Plane, Function.Injective (lifted b1 b2 x) →
      (Nat.card {i : Fin N // ¬ Good R ε (lifted b1 b2 x) (i, 0)} : ℝ) ≤
        C * perExcess b1 b2 x

/-- Expected excess per period and probability for each particle to be defective. -/
def PeriodicGibbs : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ β₀ C : ℝ, 0 < β₀ ∧ 0 < C ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ N : ℕ, 1 ≤ N → ∀ b1 b2 : ℤ × ℤ,
      (b1.1 * b2.2 - b1.2 * b2.1).natAbs = N →
      IsProbabilityMeasure (perGibbs β b1 b2 N) ∧
      (∫⁻ x, ENNReal.ofReal (perExcess b1 b2 x) ∂(perGibbs β b1 b2 N)) ≤
        ENNReal.ofReal (C * (N + Real.log β) / β) ∧
      ∀ i : Fin N, perGibbs β b1 b2 N {x | ¬ Good R ε (lifted b1 b2 x) (i, 0)} ≤
        ENNReal.ofReal (C * (1 + Real.log β / N) / β)

end LJ.Local
