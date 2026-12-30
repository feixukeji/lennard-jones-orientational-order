import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-!
# Two-dimensional Lennard-Jones crystallization: statements

All definitions use Mathlib notions only.  The constants `aLJ` (optimal spacing) and `eTri`
(energy per particle of the optimal triangular lattice) are defined by lattice sums; no
numerical value enters any definition.

The two final statements are `EnergyBound` (finitely many particles) and `PeriodicUniqueness`
(periodic configurations).  They are proved in `LJ/Unconditional.lean`.
-/

open Filter Topology

namespace LJ

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The Lennard-Jones 12-6 potential, normalised to have its minimum `-1` at `r = 1`. -/
noncomputable def V (r : ℝ) : ℝ := (r ^ 12)⁻¹ - 2 * (r ^ 6)⁻¹

/-- Point `m (a, 0) + n (a/2, a √3/2)` of the triangular lattice of spacing `a`. -/
noncomputable def triPoint (a : ℝ) (p : ℤ × ℤ) : Plane :=
  !₂[a * ((p.1 : ℝ) + (p.2 : ℝ) / 2), a * (Real.sqrt 3 / 2 * (p.2 : ℝ))]

/-- Epstein zeta function `Z(s) = ∑_{v ∈ A₂ \ 0} |v|^{-s}` of the unit triangular lattice. -/
noncomputable def zetaA2 (s : ℕ) : ℝ :=
  ∑' p : {p : ℤ × ℤ // p ≠ 0}, (‖triPoint 1 p.1‖ ^ s)⁻¹

/-- The optimal lattice spacing `a = (Z(12) / Z(6))^{1/6}`. -/
noncomputable def aLJ : ℝ := (zetaA2 12 / zetaA2 6) ^ ((6 : ℝ)⁻¹)

/-- `e_tri = ½ ∑_{v ∈ a A₂ \ 0} V(|v|)`. -/
noncomputable def eTri : ℝ :=
  (1 / 2) * ∑' p : {p : ℤ × ℤ // p ≠ 0}, V ‖triPoint aLJ p.1‖

/-! ## Finitely many particles -/

/-- `∑_{i<j} V(|x_i - x_j|)`. -/
noncomputable def energy {N : ℕ} (x : Fin N → Plane) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, V (dist (x i) (x j))

/-- Infimum of the energy over configurations of `N` distinct points. -/
noncomputable def minEnergy (N : ℕ) : ℝ :=
  sInf ((fun x : Fin N → Plane => energy x) '' {x | Function.Injective x})

/-- Every configuration of `N ≥ 2` distinct points has energy `> N e_tri`, and the minimal
energy per particle converges to `e_tri`. -/
def EnergyBound : Prop :=
  (∀ N : ℕ, 2 ≤ N → ∀ x : Fin N → Plane, Function.Injective x → (N : ℝ) * eTri < energy x) ∧
  Tendsto (fun N : ℕ => minEnergy N / N) atTop (𝓝 eTri)

/-! ## Periodic configurations -/

/-- A periodic configuration: a lattice given by a basis of the plane, and finitely many
pairwise incongruent points. -/
structure PeriodicConfig where
  basis : Module.Basis (Fin 2) ℝ Plane
  n : ℕ
  n_pos : 0 < n
  pts : Fin n → Plane
  incongruent : ∀ i j, pts i - pts j ∈ Submodule.span ℤ (Set.range basis) → i = j

namespace PeriodicConfig

/-- The period lattice. -/
def lattice (C : PeriodicConfig) : Submodule ℤ Plane := Submodule.span ℤ (Set.range C.basis)

/-- The point set `⋃ i, (v_i + Λ)`. -/
def carrier (C : PeriodicConfig) : Set Plane := {x | ∃ i, x - C.pts i ∈ C.lattice}

/-- Energy per particle `(1 / 2n) ∑_i ∑_{X ∈ C \ v_i} V(|X - v_i|)`. -/
noncomputable def energy (C : PeriodicConfig) : ℝ :=
  (2 * (C.n : ℝ))⁻¹ *
    ∑ i, ∑' X : {X : Plane // X ∈ C.carrier ∧ X ≠ C.pts i}, V (dist (C.pts i) X.1)

end PeriodicConfig

/-- `S` is a triangular lattice of spacing `aLJ`, up to an isometry of the plane. -/
def IsOptimalTriangular (S : Set Plane) : Prop :=
  ∃ φ : Plane ≃ᵢ Plane, S = φ '' Set.range (triPoint aLJ)

/-- Every periodic configuration has energy per particle `≥ e_tri`, with equality exactly for
the triangular lattice of spacing `aLJ` (up to isometry). -/
def PeriodicUniqueness : Prop :=
  ∀ C : PeriodicConfig, eTri ≤ C.energy ∧ (C.energy = eTri ↔ IsOptimalTriangular C.carrier)

end LJ
