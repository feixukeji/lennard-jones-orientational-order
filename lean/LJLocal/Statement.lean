import LJ.Statement
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Data.Nat.Sqrt

/-!
# Strengthened two-dimensional Lennard-Jones crystallization: statements

Only Mathlib notions and `V`, `aLJ`, `eTri`, `energy`, `minEnergy`, `triPoint` of
`LJ/Statement.lean` are used.
-/

open MeasureTheory Filter Topology

namespace LJ.Local

open LJ

/-- The point `x i` is `(R, ε)`-regular: after a linear isometry `Q`, every
point `v` of the lattice `a A₂` with `|v| ≤ R + a` has a particle within `min ε (a/4)` of
`x i + Q v`, and these particles cover all particles within distance `R` of `x i`. -/
def Good {ι : Type*} (R ε : ℝ) (x : ι → Plane) (i : ι) : Prop :=
  ∃ Q : Plane ≃ₗᵢ[ℝ] Plane, ∃ π : ℤ × ℤ → ι,
    (∀ p, ‖triPoint aLJ p‖ ≤ R + aLJ → ‖x (π p) - x i - Q (triPoint aLJ p)‖ ≤ min ε (aLJ / 4)) ∧
    (∀ j, ‖x j - x i‖ ≤ R → ∃ p, ‖triPoint aLJ p‖ ≤ R + aLJ ∧ π p = j)

/-- One-to-one correspondence between `a A₂ ∩ B_R` (rotated) and the particles in `B_R(x i)`. -/
def Matched {ι : Type*} (R ε : ℝ) (x : ι → Plane) (i : ι) : Prop :=
  ∃ Q : Plane ≃ₗᵢ[ℝ] Plane,
    ∃ e : {p : ℤ × ℤ // ‖triPoint aLJ p‖ ≤ R} ≃ {j : ι // ‖x j - x i‖ ≤ R},
      ∀ p, ‖x (e p).1 - x i - Q (triPoint aLJ p.1)‖ ≤ ε

/-- `R` stays at distance `> ε` from every shell radius of `a A₂`. -/
def ShellFree (R ε : ℝ) : Prop := ∀ p : ℤ × ℤ, ‖triPoint aLJ p‖ ∉ Set.Icc (R - ε) (R + ε)

/-- Number of particles that are not `(R, ε)`-regular. -/
noncomputable def nBad (R ε : ℝ) {N : ℕ} (x : Fin N → Plane) : ℕ :=
  Nat.card {i : Fin N // ¬ Good R ε x i}

/-- Energy excess `δ(x) = E(x) - N e_tri`. -/
noncomputable def excess {N : ℕ} (x : Fin N → Plane) : ℝ := energy x - N * eTri

/-- Away from the shell radii, a regular particle sees exactly the lattice. -/
def MatchedOfGood : Prop :=
  ∀ (R ε : ℝ), 0 ≤ ε → ε ≤ aLJ / 4 → ShellFree R ε →
    ∀ {ι : Type} (x : ι → Plane) (i : ι), Good R ε x i → Matched R ε x i

/-- The number of defective particles is at most linear in the energy excess. -/
def LocalOrder : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (x : Fin N → Plane), Function.Injective x → (nBad R ε x : ℝ) ≤ C * excess x

/-- If the excess is `o(N)`, the proportion of defective particles tends to `0`. -/
def SmallExcess : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ x : ∀ N : ℕ, Fin N → Plane, (∀ N, Function.Injective (x N)) →
    (∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, excess (x N) ≤ η * N) →
    Tendsto (fun N : ℕ => (nBad R ε (x N) : ℝ) / N) atTop (𝓝 0)

/-- Ground states (and all configurations within `1` of the infimum) have `O(√N)`
defective particles. -/
def GroundStates : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, 1 ≤ N → ∀ x : Fin N → Plane, Function.Injective x → energy x ≤ minEnergy N + 1 →
      (nBad R ε x : ℝ) ≤ C * Real.sqrt N

/-- The surface energy is of order `√N`. -/
def SurfaceEnergy : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    (∀ x : Fin N → Plane, Function.Injective x → c * Real.sqrt N ≤ excess x) ∧
    c * Real.sqrt N ≤ minEnergy N - N * eTri ∧ minEnergy N - N * eTri ≤ C * Real.sqrt N

/-! ### Positive temperature, hard walls -/

/-- Lattice indices of a reference configuration: rows of length `⌊√N⌋`. -/
def refIdx (N : ℕ) (k : Fin N) : ℤ × ℤ := (((k : ℕ) % N.sqrt : ℕ), ((k : ℕ) / N.sqrt : ℕ))

/-- An admissible hard-wall container for `N` particles: its `a`-neighbourhood has area at
most `κ N`, and it has room for some `a/2`-separated reference configuration with energy excess
at most `κ √N` (balls of radius `a/4` around it lie inside). -/
def HardWall (κ : ℝ) (N : ℕ) (Λ : Set Plane) : Prop :=
  MeasurableSet Λ ∧ volume (Metric.cthickening aLJ Λ) ≤ ENNReal.ofReal (κ * N) ∧
    ∃ c : Fin N → Plane, (∀ i j, i ≠ j → aLJ / 2 ≤ ‖c i - c j‖) ∧
      excess c ≤ κ * Real.sqrt N ∧ ∀ i, Metric.closedBall (c i) (aLJ / 4) ⊆ Λ

/-- Unnormalised Gibbs measure of `N` particles in `Λ` at inverse temperature `β`. -/
noncomputable def gibbsWeight (β : ℝ) (Λ : Set Plane) (N : ℕ) : Measure (Fin N → Plane) :=
  (volume.restrict (Set.univ.pi fun _ : Fin N => Λ)).withDensity
    fun x => ENNReal.ofReal (Real.exp (-β * energy x))

/-- Gibbs probability measure. -/
noncomputable def gibbs (β : ℝ) (Λ : Set Plane) (N : ℕ) : Measure (Fin N → Plane) :=
  (gibbsWeight β Λ N Set.univ)⁻¹ • gibbsWeight β Λ N

/-- The expected number of defective particles is at most `C (T + N^{-1/2}) N`. -/
def HardWallGibbs : Prop :=
  ∀ R ε κ : ℝ, 0 < R → 0 < ε → 0 < κ → ∃ β₀ C : ℝ, 0 < β₀ ∧ 0 < C ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ N : ℕ, 1 ≤ N → ∀ Λ : Set Plane, HardWall κ N Λ →
      IsProbabilityMeasure (gibbs β Λ N) ∧
      ∑ i, gibbs β Λ N {x | ¬ Good R ε x i} ≤
        ENNReal.ofReal (C * (1 / β + 1 / Real.sqrt N) * N)

/-- The hypotheses of `HardWallGibbs` are satisfiable. -/
def HardWallExists : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ N : ℕ, 1 ≤ N → ∃ Λ : Set Plane, IsCompact Λ ∧ HardWall κ N Λ

/-! ### Arbitrary infinite configurations -/

/-- `X` is a set of points of the plane whose traces on discs
are finite; `T m` is the trace on the disc of radius `m`.  If the excess of `T m` is
`o(#T m)`, the proportion of points of `T m` that are regular **in `X`** tends to `1`. -/
def InfiniteConfigurations : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ (X : Set Plane) (T : ℕ → Finset Plane),
    (∀ m : ℕ, (T m : Set Plane) = X ∩ Metric.closedBall 0 m) →
    (∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop,
      excess (fun i : Fin (T m).card => ((T m).equivFin.symm i).1) ≤ η * (T m).card) →
    ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop,
      (Nat.card {y : Plane // ∃ h : y ∈ X, y ∈ T m ∧
          ¬ Good R ε (Subtype.val : X → Plane) ⟨y, h⟩} : ℝ) ≤ η * (T m).card

end LJ.Local
