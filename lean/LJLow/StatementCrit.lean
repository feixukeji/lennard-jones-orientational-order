import LJLow.StatementHeat
import LJLocal.HexExact
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Corollary 11.7: a criterion for the pointwise limit of the specific heat, statement

The sites of the lattice `L` are given by their coordinates in `ℤ²`; `eu k`, `k ∈ ℤ/6`, are the coordinates of the six
shortest vectors `e_k` of `L`.
-/

open MeasureTheory Set
open scoped ContDiff

namespace LJ.LowStatement

open LJ LJ.Local

/-- The rotation `ϖ` of `L` by 60 degrees. -/
def rot60 (v : ℤ × ℤ) : ℤ × ℤ := (-v.2, v.1 + v.2)

/-- The distance from `0` in the graph metric of `L`. -/
def hexLen (v : ℤ × ℤ) : ℤ := max (max |v.1| |v.2|) |v.1 + v.2|

/-- The finitely supported function on `L` with Fourier series `F̂(q) = |(1/#B) ∑_{v ∈ B} e^{iq·v}|²`, as an element of the
convolution algebra. -/
noncomputable def meanSq (B : Finset (ℤ × ℤ)) : AddMonoidAlgebra ℝ (ℤ × ℤ) :=
  ∑ v ∈ B, ∑ w ∈ B, AddMonoidAlgebra.single (v - w) ((B.card : ℝ) ^ 2)⁻¹

/-- The kernel `k` with Fourier series `k̂ = (1 - F̂)^40`; the product is convolution. -/
noncomputable def fieldKer (B : Finset (ℤ × ℤ)) (v : ℤ × ℤ) : ℝ := ((1 - meanSq B) ^ 40).coeff v

/-- The ball `P` of radius `R` about `0` in the graph metric. -/
def patSet (R : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R).filter fun v => hexLen v ≤ R

/-- A pattern at `x`: a map `Φ` of `P` into the configuration `Y` with the properties (P1)-(P3); its values outside `P` do not
matter. -/
structure IsPattern (ℓ τ : ℝ) (R : ℕ) (Y : Set Plane) (x : Plane) (Φ : ℤ × ℤ → Plane) : Prop where
  zero : Φ 0 = x
  mem : ∀ v ∈ patSet R, Φ v ∈ Y
  inj : Set.InjOn Φ (patSet R)
  near : ∀ v ∈ patSet R, ∀ k, v + eu k ∈ patSet R → |‖Φ (v + eu k) - Φ v‖ ^ 2 / ℓ ^ 2 - 1| < 2 * τ
  orient : ∀ v ∈ patSet R, ∀ k, v + eu k ∈ patSet R → v + eu (k + 1) ∈ patSet R →
    0 < cross (Φ (v + eu k) - Φ v) (Φ (v + eu (k + 1)) - Φ v)
  sep : ∀ v ∈ patSet R, ∀ y ∈ Y, y ≠ Φ v → 8 / 10 * ℓ < ‖y - Φ v‖

/-- The cutoff functions `θ₀` and `θ₁`.  (The smoothness of `√(1 - θ₁)` is not needed.) -/
structure Cutoffs (θ₀ θ₁ : ℝ → ℝ) : Prop where
  smooth₀ : ContDiff ℝ ∞ θ₀
  smooth₁ : ContDiff ℝ ∞ θ₁
  mem₀ : ∀ t, θ₀ t ∈ Icc (0 : ℝ) 1
  mem₁ : ∀ t, θ₁ t ∈ Icc (0 : ℝ) 1
  one₀ : ∀ t, |t| ≤ 1 → θ₀ t = 1
  zero₀ : ∀ t, 3 / 2 ≤ |t| → θ₀ t = 0
  zero₁ : ∀ t, t ≤ 0.85 → θ₁ t = 0
  one₁ : ∀ t, 0.9 ≤ t → θ₁ t = 1

/-- The factor `χ(Φ)`.  Each pair of nearest neighbours in `P` is `{v, v + e_k}` for one `v ∈ P` and one `k ∈ {0, 1, 2}`. -/
noncomputable def patCut (θ₀ θ₁ : ℝ → ℝ) (ℓ τ : ℝ) (R : ℕ) (Y : Set Plane) (Φ : ℤ × ℤ → Plane) : ℝ :=
  (∏ v ∈ patSet R, ∏ k ∈ ({0, 1, 2} : Finset (Fin 6)),
    if v + eu k ∈ patSet R then θ₀ ((‖Φ (v + eu k) - Φ v‖ ^ 2 / ℓ ^ 2 - 1) / τ) else 1) *
  ∏ v ∈ patSet R, ∏ᶠ y ∈ Y \ {Φ v}, θ₁ (‖y - Φ v‖ / ℓ)

/-- `χ(Φ) ∑_{v ∈ P} k(v) Φ(v)`. -/
noncomputable def patVal (θ₀ θ₁ : ℝ → ℝ) (B : Finset (ℤ × ℤ)) (ℓ τ : ℝ) (R : ℕ) (Y : Set Plane) (Φ : ℤ × ℤ → Plane) : Plane :=
  patCut θ₀ θ₁ ℓ τ R Y Φ • ∑ v ∈ patSet R, fieldKer B v • Φ v

open Classical in
/-- The value for a pattern `Φ` at `x`, and `0` if there is none. -/
noncomputable def patField (θ₀ θ₁ : ℝ → ℝ) (B : Finset (ℤ × ℤ)) (ℓ τ : ℝ) (R : ℕ) (Y : Set Plane) (x : Plane) : Plane :=
  if h : ∃ Φ, IsPattern ℓ τ R Y x Φ then patVal θ₀ θ₁ B ℓ τ R Y h.choose else 0

/-- The configuration `Y = X ∪ (L \ S)`. -/
def frozenConf (ℓ : ℝ) (S : Finset (ℤ × ℤ)) {N : ℕ} (x : Fin N → Plane) : Set Plane :=
  range x ∪ {y | ∃ p, p ∉ S ∧ y = triPoint ℓ p}

/-- The cutoff `ψ` near the frozen particles; `C` does not depend on `S`. -/
structure WallCut (ℓ C : ℝ) (S : Finset (ℤ × ℤ)) (ψ : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  mem : ∀ x, ψ x ∈ Icc (0 : ℝ) 1
  zero : ∀ x p, p ∉ S → ‖x - triPoint ℓ p‖ ≤ 2 * ℓ → ψ x = 0
  one : ∀ x, (∀ p, p ∉ S → 3 * ℓ ≤ ‖x - triPoint ℓ p‖) → ψ x = 1
  bound : ∀ x, ‖fderiv ℝ ψ x‖ ≤ C

/-- The vector field `ξ` on the configurations of `N` mobile particles. -/
noncomputable def crField (θ₀ θ₁ : ℝ → ℝ) (ψ : Plane → ℝ) (B : Finset (ℤ × ℤ)) (ℓ τ : ℝ) (R : ℕ) (S : Finset (ℤ × ℤ)) {N : ℕ}
    (x : Fin N → Plane) : Fin N → Plane :=
  fun i => ψ (x i) • patField θ₀ θ₁ B ℓ τ R (frozenConf ℓ S x) (x i)

/-- The divergence `∑_x ∇_x · ξ_x`. -/
noncomputable def divg {N : ℕ} (ξ : (Fin N → Plane) → Fin N → Plane) (x : Fin N → Plane) : ℝ :=
  ∑ i, ∑ a, fderiv ℝ ξ x (Pi.single i (EuclideanSpace.single a 1)) i a

/-- `A = β ∑_x ξ_x · ∇_x U - div ξ`. -/
noncomputable def crA (β : ℝ) {N : ℕ} (U : (Fin N → Plane) → ℝ) (ξ : (Fin N → Plane) → Fin N → Plane) (x : Fin N → Plane) : ℝ :=
  β * fderiv ℝ U x (ξ x) - divg ξ x

/-- The variance of `f` for the density on `Λ^N` proportional to `e^{-β U}`. -/
noncomputable def varOf (β : ℝ) (Λ : Set Plane) {N : ℕ} (U f : (Fin N → Plane) → ℝ) : ℝ :=
  mean β Λ U fun x => (f x - mean β Λ U f) ^ 2

/-- **Corollary 11.7.**  `B` is the set `B₀`, `R` is `R₁`, and `W = β δ - A/2` with `δ = H(X) - H(S)`.  The first part of the
conclusion says that the field does not depend on the choice of the pattern (Lemma 11.2 (a)), and the second one that `W` has a
finite second moment, so that its variance makes sense. -/
def Criterion : Prop := ∀ m n ℓ : ℝ, 2 < n → n < m → 0 < ℓ → ℓ ≤ Gen.spacing m n → ∀ η : ℝ, 0 < η →
  ∃ B : Finset (ℤ × ℤ), B.Nonempty ∧ (∀ v ∈ B, rot60 v ∈ B) ∧
  ∀ R : ℕ, 2 ≤ R → (∀ v, fieldKer B v ≠ 0 → hexLen v ≤ R - 1) → ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
  ∀ θ₀ θ₁ : ℝ → ℝ, Cutoffs θ₀ θ₁ →
    (∀ Y x Φ, IsPattern ℓ τ R Y x Φ → patField θ₀ θ₁ B ℓ τ R Y x = patVal θ₀ θ₁ B ℓ τ R Y Φ) ∧
    ∀ Cψ : ℝ, ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∃ r C : ℝ, ∀ S : Finset (ℤ × ℤ), S.Nonempty → ∀ ψ, WallCut ℓ Cψ S ψ →
      let U : (Fin S.card → Plane) → ℝ := frozenEnergy m n ℓ S
      let W : (Fin S.card → Plane) → ℝ := fun x =>
        β * (U x - crystalEnergy m n ℓ S) - 1 / 2 * crA β U (crField θ₀ θ₁ ψ B ℓ τ R S) x
      IntegrableOn (fun x => W x ^ 2 * Real.exp (-β * U x)) (confs (voronoiUnion ℓ S) S.card) ∧
      varOf β (voronoiUnion ℓ S) U W ≤
        β ^ 2 * variance β (voronoiUnion ℓ S) U - (1 - η) * S.card + C * (boundary ℓ r S).card ∧
      β * √(variance β (voronoiUnion ℓ S) U) ≤
        √(varOf β (voronoiUnion ℓ S) U W) + √((1 + η) * S.card + C * (boundary ℓ r S).card)

end LJ.LowStatement
