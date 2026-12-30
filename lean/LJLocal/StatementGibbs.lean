import LJLocal.StatementPoint
import LJLocal.StatementFrozen

/-!
# Infinite-volume Gibbs states: statement of Theorem 1.7

A tempered Gibbs state is a probability measure on locally finite configurations which gives full
mass to the tempered configurations of Ruelle and satisfies the DLR equations for all squares.

The paper quotes two theorems from the literature: Ruelle's bounds for the correlation functions
and Richthammer's theorem that every such state is translation invariant.  Here translation
invariance is a hypothesis (`Stationary P`).  No bound for the correlation functions is assumed;
what is needed is proved in `GibbsMoment.lean`.
-/

open MeasureTheory
open scoped ENNReal

namespace LJ.Local

open LJ

/-- The half-open square with lower left corner `z` and side `s`. -/
def square (z : Plane) (s : ℝ) : Set Plane := {x | ∀ i, z i ≤ x i ∧ x i < z i + s}

/-- A point with integer coordinates. -/
noncomputable def intPt (r : ℤ × ℤ) : Plane := !₂[(r.1 : ℝ), (r.2 : ℝ)]

namespace Config

/-- The configuration outside `Λ`. -/
def out (S : Config) (Λ : Set Plane) : Config :=
  ⟨S.1 \ Λ, fun r => (S.2 r).subset fun _ h => ⟨h.1.1, h.2⟩⟩

/-- The configuration `S` together with the points `x i`. -/
def add {n : ℕ} (S : Config) (x : Fin n → Plane) : Config :=
  ⟨Set.range x ∪ S.1, fun r => by
    rw [Set.union_inter_distrib_right]
    exact ((Set.finite_range x).subset Set.inter_subset_left).union (S.2 r)⟩

end Config

/-- `W(X, ξ) = ∑_{x ∈ X, y ∈ ξ} V(x - y)`. -/
noncomputable def outer {n : ℕ} (x : Fin n → Plane) (ξ : Config) : ℝ :=
  ∑ i, ∑' y : ξ.1, V (dist (x i) y.1)

/-- The Boltzmann factor `e^{-β (E(X) + W(X, ξ) - μ #X)}`. -/
noncomputable def gWeight (β μ : ℝ) (ξ : Config) {n : ℕ} (x : Fin n → Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-β * (energy x + outer x ξ - μ * n)))

/-- Expectation with respect to the Poisson process of intensity one in `Λ`. -/
noncomputable def poissonInt (Λ : Set Plane) (f : ∀ n : ℕ, (Fin n → Plane) → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(volume Λ).toReal)) *
    ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ * ∫⁻ x in Set.univ.pi (fun _ : Fin n => Λ), f n x

/-- The partition function `Z_Λ(ξ)`. -/
noncomputable def partG (β μ : ℝ) (Λ : Set Plane) (ξ : Config) : ℝ≥0∞ :=
  poissonInt Λ fun _ x => gWeight β μ ξ x

/-- Tempered configurations: `∑_{|r| ≤ l} n_r² ≤ C (2l+1)²` for all `l`, where `n_r` is the number
of points in the unit square at `r ∈ ℤ²`. -/
def Tempered (S : Config) : Prop :=
  ∃ C : ℕ, ∀ l : ℕ, ∑ r ∈ Finset.Icc (-(l : ℤ)) l ×ˢ Finset.Icc (-(l : ℤ)) l,
    S.meas (square (intPt r) 1) ^ 2 ≤ C * (2 * l + 1) ^ 2

/-- Tempered Gibbs states at inverse temperature `β` and chemical potential `μ`: the conditional
law of the configuration in a square `Λ`, given the configuration `ξ` outside, has the density
`Z_Λ(ξ)⁻¹ e^{-β (E(X) + W(X, ξ) - μ #X)}` with respect to the Poisson process. -/
structure IsGibbs (β μ : ℝ) (P : Measure Config) : Prop where
  prob : IsProbabilityMeasure P
  tempered : ∀ᵐ S ∂P, Tempered S
  dlr : ∀ (z : Plane) (s : ℝ), 0 < s → ∀ f : Config → ℝ≥0∞, Measurable f →
    ∫⁻ S, f S ∂P = ∫⁻ S, (partG β μ (square z s) (S.out (square z s)))⁻¹ *
      poissonInt (square z s) (fun _ x =>
        gWeight β μ (S.out (square z s)) x * f ((S.out (square z s)).add x)) ∂P

/-- The density `ρ`: the expected number of points in a unit square. -/
noncomputable def density (P : Measure Config) : ℝ≥0∞ := ∫⁻ S, S.meas (square 0 1) ∂P

/-- The point `x` belongs to `S` and is `(R, ε)`-defective at spacing `ℓ = a t^{-1/6}`: defective
after multiplication of the configuration by `a / ℓ`. -/
def DefectAt (t R ε : ℝ) (S : Config) (x : Plane) : Prop :=
  ∃ h : x ∈ S.1, ¬ Good R ε (fun y : S.1 => (aLJ / spc t) • (y : Plane)) ⟨x, h⟩

/-- The density of the points which are `(R, ε)`-defective at spacing `ℓ`. -/
noncomputable def defectDensity (P : Measure Config) (t R ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ S, S.meas {x | x ∈ square 0 1 ∧ DefectAt t R ε S x} ∂P

/-- The density of `ℓ A₂`. -/
noncomputable def rhoT (t : ℝ) : ℝ := 2 / (√3 * spc t ^ 2)

/-- Theorem 1.7 for translation invariant tempered Gibbs states of the `(12, 6)` potential.  In
(c) the quotient of the two densities is the probability, under the Palm distribution, that the
particle at the origin is defective. -/
def GibbsStates : Prop :=
  ∀ β μ : ℝ, 1e12 ≤ β → ∀ P : Measure Config, IsGibbs β μ P → Stationary P →
    (μ < eTri → density P ≤ ENNReal.ofReal (Real.exp (-β * (eTri - μ) / 2))) ∧
    ∀ t : ℝ, 1 ≤ t → t ≤ 2 → μ = muT t →
      (∀ R ε : ℝ, 0 < R → 0 < ε → ε ≤ aLJ / 4 →
        (Measurable fun S : Config => S.meas {x | x ∈ square 0 1 ∧ DefectAt t R ε S x}) ∧
        defectDensity P t R ε ≤
          ENNReal.ofReal (2 * Creg R ε * (1 / β) * (rhoT t * Real.log β + 52))) ∧
      (eTri + 40 * (1 / β) * Real.log β ≤ μ →
        ENNReal.ofReal (rhoT 1 / 2) ≤ density P ∧
        ∀ R ε : ℝ, 0 < R → 0 < ε → ε ≤ aLJ / 4 →
          defectDensity P t R ε / density P ≤ ENNReal.ofReal (430 * Creg R ε * (1 / β)))

end LJ.Local
