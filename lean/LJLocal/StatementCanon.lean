import LJLocal.StatementFrozen

/-!
# Canonical ensembles with the explicit constants of the paper: statements (a) and (c)

`T = 1/β`.  In both cases `N` particles have density proportional to `e^{-βE}`, where `E` includes
the frozen, respectively the periodic, interactions.
-/

open MeasureTheory

namespace LJ.Local

open LJ

/-- The Voronoi cell of a site of `ℓ A₂`. -/
def voronoi (ℓ : ℝ) (p : ℤ × ℤ) : Set Plane :=
  {z | ∀ q, ‖z - triPoint ℓ p‖ ≤ ‖z - triPoint ℓ q‖}

/-- The container of the mobile particles: it contains the discs of radius `ℓ/100` about the sites
in `S`, and is contained in the union of their Voronoi cells. -/
def FrozenBox (ℓ : ℝ) (S : Finset (ℤ × ℤ)) (Λ : Set Plane) : Prop :=
  (∀ p ∈ S, Metric.ball (triPoint ℓ p) (ℓ / 100) ⊆ Λ) ∧ ∀ z ∈ Λ, ∃ p ∈ S, z ∈ voronoi ℓ p

/-- Unnormalised Gibbs measure with frozen particles at the sites outside `S`. -/
noncomputable def frozenWeight (β ℓ : ℝ) (S : Finset (ℤ × ℤ)) (Λ : Set Plane) (N : ℕ) :
    Measure (Fin N → Plane) :=
  (volume.restrict (Set.univ.pi fun _ : Fin N => Λ)).withDensity
    fun x => ENNReal.ofReal (Real.exp (-β * frozenEnergy ℓ S x))

/-- The frozen boundary ensemble. -/
noncomputable def frozenGibbs (β ℓ : ℝ) (S : Finset (ℤ × ℤ)) (Λ : Set Plane) (N : ℕ) :
    Measure (Fin N → Plane) :=
  (frozenWeight β ℓ S Λ N Set.univ)⁻¹ • frozenWeight β ℓ S Λ N

/-- Theorem 1.6 (a).  The expected excess is at most `76 N T`, with a Gaussian-free exponential
tail, and the expected proportion of mobile particles which are `(R, ε)`-defective at spacing `ℓ`
is at most `76 C(R, ε) T`. -/
def CanonicalFrozen : Prop :=
  ∀ β : ℝ, 4e10 ≤ β → ∀ t : ℝ, 1 ≤ t → t ≤ 2 → ∀ (S : Finset (ℤ × ℤ)) (N : ℕ), S.card = N →
    1 ≤ N → ∀ Λ : Set Plane, FrozenBox (spc t) S Λ →
      IsProbabilityMeasure (frozenGibbs β (spc t) S Λ N) ∧
      (∫⁻ x, ENNReal.ofReal (frozenExcess t S x) ∂(frozenGibbs β (spc t) S Λ N) ≤
        ENNReal.ofReal (76 * N * (1 / β))) ∧
      (∀ s : ℝ, frozenGibbs β (spc t) S Λ N {x | N * (76 * (1 / β) + s) ≤ frozenExcess t S x} ≤
        ENNReal.ofReal (Real.exp (-β * N * s / 2))) ∧
      ∀ R ε : ℝ, 0 < R → 0 < ε → ε ≤ aLJ / 4 →
        ∫⁻ x, ENNReal.ofReal
            ((Nat.card {i : Fin N // ¬ Good R ε (rescaled t S x) (Sum.inl i)} : ℝ) / N)
          ∂(frozenGibbs β (spc t) S Λ N) ≤ ENNReal.ofReal (76 * Creg R ε * (1 / β))

/-- Theorem 1.6 (c). -/
def CanonicalPeriodic : Prop :=
  ∀ β : ℝ, 4e10 ≤ β → ∀ N : ℕ, 1 ≤ N → ∀ b1 b2 : ℤ × ℤ,
    (b1.1 * b2.2 - b1.2 * b2.1).natAbs = N →
      IsProbabilityMeasure (perGibbs β b1 b2 N) ∧
      (∫⁻ x, ENNReal.ofReal (perExcess b1 b2 x) ∂(perGibbs β b1 b2 N) ≤
        ENNReal.ofReal ((64 * N + 3 * Real.log β + 1) * (1 / β))) ∧
      ∀ R ε : ℝ, 0 < R → 0 < ε → ε ≤ aLJ / 4 → ∀ i : Fin N,
        perGibbs β b1 b2 N {x | ¬ Good R ε (lifted b1 b2 x) (i, 0)} ≤
          ENNReal.ofReal (Creg R ε * (64 + (3 * Real.log β + 1) / N) * (1 / β))

end LJ.Local
