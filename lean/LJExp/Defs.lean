import LJLocal.StatementGen
import LJLocal.StatementGibbs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Exponential bounds at low temperature: definitions

Section 1.4 of the paper (version 3), for all real exponents `2 < n < m`.  Only Mathlib notions and
the definitions of `LJ/Statement.lean`, `LJLocal/StatementGen.lean`, `StatementPoint.lean`,
`StatementGibbs.lean` are used.

A Gibbs state is a law on locally finite configurations which satisfies the conditional
distributions in all squares, with finite normalising integrals.  Neither temperedness nor
translation invariance is part of the definition.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LJ.Exp

open LJ LJ.Local

/-! ### Crystals at the spacing `ℓ_t = a t^{-1/n}` -/

/-- The spacing `ℓ_t = a t^{-1/n}`. -/
noncomputable def ell (m n t : ℝ) : ℝ := Gen.spacing m n * t ^ (-(1 / n))

/-- `r_t = (a₀ ℓ_t²)⁻¹`, `a₀ = √3/2`: the density of `ℓ_t A₂`. -/
noncomputable def rT (m n t : ℝ) : ℝ := (√3 / 2 * ell m n t ^ 2)⁻¹

/-- `e_t = |e| (n t^{m/n} - m t) / (m - n)`: the energy per particle of `ℓ_t A₂`. -/
noncomputable def eT (m n t : ℝ) : ℝ := |Gen.e m n| * ((n * t ^ (m / n) - m * t) / (m - n))

/-- `g_t = (n/2) t e_t'`. -/
noncomputable def gT (m n t : ℝ) : ℝ := n / 2 * t * deriv (eT m n) t

/-- The chemical potential `μ_t = e_t + g_t` at zero temperature. -/
noncomputable def muT (m n t : ℝ) : ℝ := eT m n t + gT m n t

/-- The pressure `p_t = r_t g_t` at zero temperature. -/
noncomputable def pT (m n t : ℝ) : ℝ := rT m n t * gT m n t

/-! ### Gibbs states -/

open Classical in
/-- The Boltzmann factor `e^{-β (E(X) + W(X, ξ) - μ #X)}`, `W(X, ξ) = ∑_{x ∈ X, y ∈ ξ} V(x - y)`.
`V` is positive only at bounded distances and `ξ` is locally finite, so the sum over `ξ` either
converges absolutely or is `-∞`; in the second case the Boltzmann factor is `∞`. -/
noncomputable def gWeight (m n β μ : ℝ) (ξ : Config) {N : ℕ} (x : Fin N → Plane) : ℝ≥0∞ :=
  if ∀ i, Summable fun y : ξ.1 => Gen.V m n (dist (x i) y.1) then
    ENNReal.ofReal (Real.exp (-β * (Gen.energy m n x +
      ∑ i, ∑' y : ξ.1, Gen.V m n (dist (x i) y.1) - μ * N)))
  else ⊤

/-- The normalising integral in `Λ` with the configuration `ξ` outside, with respect to the Poisson
process of intensity one. -/
noncomputable def partG (m n β μ : ℝ) (Λ : Set Plane) (ξ : Config) : ℝ≥0∞ :=
  poissonInt Λ fun _ x => gWeight m n β μ ξ x

/-- Gibbs states at `(β, μ)`: probability measures on the locally finite configurations such that,
for every square `Λ`, the normalising integral is finite almost surely, and the conditional law of
the configuration in `Λ` given the configuration `ξ` outside has the density
`Z_Λ(ξ)⁻¹ e^{-β (E(X) + W(X, ξ) - μ #X)}` with respect to the Poisson process. -/
structure IsGibbs (m n β μ : ℝ) (P : Measure Config) : Prop where
  prob : IsProbabilityMeasure P
  fin : ∀ (z : Plane) (s : ℝ), 0 < s → ∀ᵐ S ∂P, partG m n β μ (Local.square z s) (S.out (Local.square z s)) ≠ ⊤
  dlr : ∀ (z : Plane) (s : ℝ), 0 < s → ∀ f : Config → ℝ≥0∞, Measurable f →
    ∫⁻ S, f S ∂P = ∫⁻ S, (partG m n β μ (Local.square z s) (S.out (Local.square z s)))⁻¹ *
      poissonInt (Local.square z s) (fun _ x =>
        gWeight m n β μ (S.out (Local.square z s)) x * f ((S.out (Local.square z s)).add x)) ∂P

/-- The point `x` belongs to `S` and is `(R, ε)`-defective at spacing `ℓ`: defective after
multiplication of the configuration by `a / ℓ`. -/
def DefectAt (m n ℓ R ε : ℝ) (S : Config) (x : Plane) : Prop :=
  ∃ h : x ∈ S.1, ¬ Gen.Regular (Gen.spacing m n) R ε
    (fun y : S.1 => (Gen.spacing m n / ℓ) • (y : Plane)) ⟨x, h⟩

/-- The intensity `ρ_u` of the points which are `(R, ε)`-defective at spacing `ℓ`. -/
noncomputable def defectDensity (m n ℓ R ε : ℝ) (P : Measure Config) : ℝ≥0∞ :=
  ∫⁻ S, S.meas {x | x ∈ Local.square 0 1 ∧ DefectAt m n ℓ R ε S x} ∂P

/-! ### The first statements -/

/-- Section 11.5: every Gibbs state is translation invariant. -/
def GibbsStationary : Prop :=
  ∀ m n β μ : ℝ, 2 < n → n < m → 0 < β → ∀ P : Measure Config, IsGibbs m n β μ P → Stationary P

/-- Section 11.5: Gibbs states exist. -/
def GibbsExists : Prop :=
  ∀ m n β μ : ℝ, 2 < n → n < m → 0 < β → ∃ P : Measure Config, IsGibbs m n β μ P

/-- Theorem 1.8, lower bounds: the intensity of the defective particles, and the probability that a
typical particle is defective (the quotient of the intensities), are at least `c e^{-C/T}`,
uniformly in the Gibbs state and in `μ` in a compact interval in `(e, ∞)`.  The spacing `ℓ` is
arbitrary here; the paper uses `ℓ_{t₀}` with `μ_{t₀} = μ`, or the spacing of the maximiser. -/
def DefectLower : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ μ₁ μ₂ : ℝ, Gen.e m n < μ₁ → μ₁ ≤ μ₂ → ∀ R ε : ℝ, 0 < R → 0 < ε →
    ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ μ ∈ Set.Icc μ₁ μ₂,
      ∀ P : Measure Config, IsGibbs m n β μ P → ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 2 * Gen.spacing m n →
        ENNReal.ofReal (c * Real.exp (-C * β)) ≤ defectDensity m n ℓ R ε P ∧
        ENNReal.ofReal (c * Real.exp (-C * β)) * density P ≤ defectDensity m n ℓ R ε P

end LJ.Exp
