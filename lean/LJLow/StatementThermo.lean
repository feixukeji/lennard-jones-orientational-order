import LJLocal.GenSpacing
import Mathlib.GroupTheory.Index
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# The harmonic free energy: statements

Section 1 of "Two-dimensional Lennard-Jones crystals at low temperature".  The potential `Gen.V m n`, the
optimal spacing `Gen.spacing m n` and the points `triPoint ℓ p`, `p ∈ ℤ²`, of the lattice `L = ℓ A₂` are those of
the first paper.  `T = 1/β` is the temperature.

`V 0 = 0` in Lean, so that diagonal terms in the double sums below do not contribute.
-/

open MeasureTheory Filter Topology

namespace LJ.LowStatement

open LJ

/-- `V(x) = V(|x|)`. -/
noncomputable def pot (m n : ℝ) (x : Plane) : ℝ := Gen.V m n ‖x‖

/-- The Hessian matrix. -/
noncomputable def hess (f : Plane → ℝ) (v : Plane) : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  fderiv ℝ (fun x => fderiv ℝ f x (EuclideanSpace.single j 1)) v (EuclideanSpace.single i 1)

/-- The dynamical matrix `D(q) = ∑_{v ∈ L \ 0} (1 - cos (q · v)) ∇²V(v)`. -/
noncomputable def dynMat (m n ℓ : ℝ) (q : Plane) : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  ∑' p : {p : ℤ × ℤ // p ≠ 0}, (1 - Real.cos (inner ℝ q (triPoint ℓ p.1))) * hess (pot m n) (triPoint ℓ p.1) i j

/-- The dual lattice `L* = {q : q · v ∈ 2π ℤ for all v ∈ L}`. -/
def dualLattice (ℓ : ℝ) : Set Plane := {q | ∀ p : ℤ × ℤ, ∃ k : ℤ, inner ℝ q (triPoint ℓ p) = 2 * Real.pi * k}

/-- A fundamental domain of `L*`. -/
def dualCell (ℓ : ℝ) : Set Plane := {q | inner ℝ q (triPoint ℓ (1, 0)) ∈ Set.Ioc 0 (2 * Real.pi) ∧
  inner ℝ q (triPoint ℓ (0, 1)) ∈ Set.Ioc 0 (2 * Real.pi)}

/-- The harmonic constant `ϑ_ℓ = -log 2π + ½ ⟨log det D⟩`; the mean value is taken over a fundamental domain of
the dual lattice. -/
noncomputable def harmConst (m n ℓ : ℝ) : ℝ :=
  -Real.log (2 * Real.pi) + 1 / 2 * ⨍ q in dualCell ℓ, Real.log (dynMat m n ℓ q).det

/-- The dynamical matrix is positive definite outside the dual lattice, and the logarithm of its determinant is
integrable, for every spacing up to the optimal one (Lemma "harm"). -/
def HarmonicConstant : Prop := ∀ m n ℓ : ℝ, 2 < n → n < m → 0 < ℓ → ℓ ≤ Gen.spacing m n →
  (∀ q : Plane, q ∉ dualLattice ℓ → (dynMat m n ℓ q).PosDef) ∧
  IntegrableOn (fun q => Real.log (dynMat m n ℓ q).det) (dualCell ℓ) ∧
  0 < volume (dualCell ℓ) ∧ volume (dualCell ℓ) < ⊤

/-! ## Frozen boundary conditions -/

/-- `H(X)`: the energy of the mobile particles `x`, including the interaction with the particles which are frozen at
the sites of `L` outside `S`. -/
noncomputable def frozenEnergy (m n ℓ : ℝ) (S : Finset (ℤ × ℤ)) {ι : Type*} [Fintype ι] (x : ι → Plane) : ℝ :=
  1 / 2 * ∑ i, ∑ j, pot m n (x i - x j) + ∑ i, ∑' p : {p : ℤ × ℤ // p ∉ S}, pot m n (x i - triPoint ℓ p.1)

/-- `H(S)`: the energy of the crystal. -/
noncomputable def crystalEnergy (m n ℓ : ℝ) (S : Finset (ℤ × ℤ)) : ℝ :=
  frozenEnergy m n ℓ S fun s : S => triPoint ℓ s.1

/-- The Voronoi cell of a site of `L`. -/
def voronoi (ℓ : ℝ) (p : ℤ × ℤ) : Set Plane := {z | ∀ q, ‖z - triPoint ℓ p‖ ≤ ‖z - triPoint ℓ q‖}

/-- The union of the Voronoi cells of the sites in `S`. -/
def voronoiUnion (ℓ : ℝ) (S : Finset (ℤ × ℤ)) : Set Plane := ⋃ p ∈ S, voronoi ℓ p

/-- The container of the mobile particles: a measurable set which contains the discs of radius `ℓ/100` about the
sites in `S` and is contained in the union of their Voronoi cells. -/
structure FrozenBox (ℓ : ℝ) (S : Finset (ℤ × ℤ)) (Λ : Set Plane) : Prop where
  meas : MeasurableSet Λ
  discs : ∀ p ∈ S, Metric.closedBall (triPoint ℓ p) (ℓ / 100) ⊆ Λ
  sub : Λ ⊆ voronoiUnion ℓ S

/-- `Λ^N`. -/
def confs (Λ : Set Plane) (N : ℕ) : Set (Fin N → Plane) := {x | ∀ i, x i ∈ Λ}

/-- The partition function `(1/N!) ∫_{Λ^N} e^{-β U(x)} dx`. -/
noncomputable def partition (β : ℝ) (Λ : Set Plane) {N : ℕ} (U : (Fin N → Plane) → ℝ) : ℝ :=
  (N.factorial : ℝ)⁻¹ * ∫ x in confs Λ N, Real.exp (-β * U x)

/-- The free energy `-T log Z`. -/
noncomputable def freeEnergy (β : ℝ) (Λ : Set Plane) {N : ℕ} (U : (Fin N → Plane) → ℝ) : ℝ :=
  -(1 / β) * Real.log (partition β Λ U)

/-- The expectation of `f` for the density on `Λ^N` proportional to `e^{-β U}`. -/
noncomputable def mean (β : ℝ) (Λ : Set Plane) {N : ℕ} (U f : (Fin N → Plane) → ℝ) : ℝ :=
  (∫ x in confs Λ N, f x * Real.exp (-β * U x)) / ∫ x in confs Λ N, Real.exp (-β * U x)

open Classical in
/-- `∂_r S`: the sites in `S` at distance at most `r` from a site of `L` outside `S`. -/
noncomputable def boundary (ℓ r : ℝ) (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  S.filter fun s => ∃ p : ℤ × ℤ, p ∉ S ∧ ‖triPoint ℓ s - triPoint ℓ p‖ ≤ r

/-- Regular sequences of sets of sites. -/
def Regular (ℓ : ℝ) (S : ℕ → Finset (ℤ × ℤ)) : Prop :=
  Tendsto (fun k => (S k).card) atTop atTop ∧
    ∀ r : ℝ, Tendsto (fun k => ((boundary ℓ r (S k)).card : ℝ) / (S k).card) atTop (𝓝 0)

/-- The iterated limit: `f` tends to zero if first `k → ∞` and then `β → ∞`, that is
`lim_{β → ∞} limsup_{k → ∞} |f β k| = 0`. -/
def IterLim (f : ℝ → ℕ → ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ᶠ k in atTop, |f β k| ≤ ε

/-- **Theorem 1.1 (a)**, frozen boundary conditions, for a crystal of any shape. -/
def FrozenFreeEnergy : Prop := ∀ m n ℓ : ℝ, 2 < n → n < m → 0 < ℓ → ℓ ≤ Gen.spacing m n → ∀ η : ℝ, 0 < η →
  ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∃ r C : ℝ, ∀ S : Finset (ℤ × ℤ), S.Nonempty → ∀ Λ : Set Plane, FrozenBox ℓ S Λ →
    |β * freeEnergy β Λ (N := S.card) (frozenEnergy m n ℓ S) - β * crystalEnergy m n ℓ S - S.card * Real.log β -
      S.card * harmConst m n ℓ| ≤ η * S.card + C * (boundary ℓ r S).card

/-- **Theorem 1.1 (b)**: the harmonic free energy and equipartition for regular sequences; `N = #S_k`,
`δ = H(X) - H(S)`. -/
def FrozenEquipartition : Prop := ∀ m n ℓ : ℝ, 2 < n → n < m → 0 < ℓ → ℓ ≤ Gen.spacing m n →
  ∀ S : ℕ → Finset (ℤ × ℤ), Regular ℓ S → ∀ Λ : ℝ → ℕ → Set Plane, (∀ β k, FrozenBox ℓ (S k) (Λ β k)) →
    IterLim (fun β k => (freeEnergy β (Λ β k) (N := (S k).card) (frozenEnergy m n ℓ (S k)) - crystalEnergy m n ℓ (S k) -
      (S k).card * (1 / β) * Real.log β - (S k).card * (1 / β) * harmConst m n ℓ) / ((S k).card * (1 / β))) ∧
    IterLim (fun β k => mean β (Λ β k) (N := (S k).card) (frozenEnergy m n ℓ (S k))
      (fun x => frozenEnergy m n ℓ (S k) x - crystalEnergy m n ℓ (S k)) / ((S k).card * (1 / β)) - 1)

/-! ## Periodic boundary conditions -/

/-- `E_Γ(X) = ½ ∑_{x ∈ X} ∑_{y ∈ (X + Γ) \ x} V(x - y)`, the energy on the torus `ℝ²/Γ`, for a sublattice `Γ` of `L`. -/
noncomputable def torusEnergy (m n ℓ : ℝ) (Γ : AddSubgroup (ℤ × ℤ)) {ι : Type*} [Fintype ι] (x : ι → Plane) : ℝ :=
  1 / 2 * ∑ i, ∑ j, ∑' p : Γ, pot m n (x i - (x j + triPoint ℓ p.1))

/-- A measurable set which represents the torus `ℝ²/Γ`. -/
structure TorusCell (ℓ : ℝ) (Γ : AddSubgroup (ℤ × ℤ)) (Λ : Set Plane) : Prop where
  meas : MeasurableSet Λ
  rep : ∀ x : Plane, ∃! p : ℤ × ℤ, p ∈ Γ ∧ x + triPoint ℓ p ∈ Λ

/-- **Theorem 1.2**, periodic boundary conditions: `Γ_k` are sublattices of `L` of index `N_k` whose shortest nonzero
vectors tend to infinity, and there are `N_k` particles.  `Gen.latEnergy m n ℓ` is `e_ℓ`. -/
def PeriodicEquipartition : Prop := ∀ m n ℓ : ℝ, 2 < n → n < m → 0 < ℓ → ℓ ≤ Gen.spacing m n →
  ∀ Γ : ℕ → AddSubgroup (ℤ × ℤ), (∀ k, (Γ k).index ≠ 0) →
    (∀ R : ℝ, ∀ᶠ k in atTop, ∀ p ∈ Γ k, p ≠ 0 → R ≤ ‖triPoint ℓ p‖) →
    ∀ Λ : ℕ → Set Plane, (∀ k, TorusCell ℓ (Γ k) (Λ k)) →
    IterLim (fun β k => (freeEnergy β (Λ k) (N := (Γ k).index) (torusEnergy m n ℓ (Γ k)) -
      (Γ k).index * Gen.latEnergy m n ℓ - (Γ k).index * (1 / β) * Real.log β -
      (Γ k).index * (1 / β) * harmConst m n ℓ) / ((Γ k).index * (1 / β))) ∧
    IterLim (fun β k => (mean β (Λ k) (N := (Γ k).index) (torusEnergy m n ℓ (Γ k)) (torusEnergy m n ℓ (Γ k)) -
      (Γ k).index * Gen.latEnergy m n ℓ) / ((Γ k).index * (1 / β)) - 1)

end LJ.LowStatement