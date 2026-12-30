import LJLocal.StatementGen
import LJLocal.StatementPoint

/-!
# Theorem 1.3 (c) for all exponents: statement
-/

open MeasureTheory Filter
open scoped ENNReal

namespace LJ.Gen

open LJ
open LJ.Local (Config Stationary meanCount rotP)

/-- `E(S ∩ B_M)`. -/
noncomputable def energyIn (m n : ℝ) (S : Config) (M : ℝ) : ℝ := energy m n (S.pts M)

/-- `E E(X ∩ B_M)`, the difference of the expectations of the positive and negative parts. -/
noncomputable def meanEnergy (m n : ℝ) (P : Measure Config) (M : ℝ) : EReal :=
  ((∫⁻ S, ENNReal.ofReal (energyIn m n S M) ∂P : ℝ≥0∞) : EReal) -
    ((∫⁻ S, ENNReal.ofReal (-energyIn m n S M) ∂P : ℝ≥0∞) : EReal)

/-- The energy per particle `liminf_M E E(X ∩ B_M) / E #(X ∩ B_M)`. -/
noncomputable def energyPerParticle (m n : ℝ) (P : Measure Config) : EReal :=
  liminf (fun M : ℝ => meanEnergy m n P M / (meanCount P M : EReal)) atTop

/-- The rotated and translated lattice `Q_θ (a A₂ + u)`. -/
def IsLat (a θ : ℝ) (u : Plane) (S : Config) : Prop :=
  S.1 = Set.range fun p : ℤ × ℤ => rotP θ (triPoint a p + u)

/-- The period cell of `a A₂`. -/
def cell (a : ℝ) : Set Plane :=
  {z | ∃ s t : ℝ, 0 ≤ s ∧ s < 1 ∧ 0 ≤ t ∧ t < 1 ∧
    z = s • triPoint a (1, 0) + t • triPoint a (0, 1)}

/-- Theorem 1.3 (c) for all exponents.  A stationary simple point process of finite positive
intensity has energy per particle at least `e`.  In case of equality, almost surely the
configuration is empty or a rotated and translated copy of `a A₂`, and given the rotation the
translation is uniformly distributed in the period cell; `L θ u` is that copy, as a configuration.
The converse also holds. -/
def StationaryGround : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ P : Measure Config, Stationary P →
    0 < meanCount P 1 → meanCount P 1 < ⊤ →
    (e m n : EReal) ≤ energyPerParticle m n P ∧
    (energyPerParticle m n P = e m n →
      (∀ᵐ S ∂P, S.1 = ∅ ∨ ∃ θ u, IsLat (spacing m n) θ u S) ∧
      ∃ L : ℝ × Plane → Config, (∀ q, IsLat (spacing m n) q.1 q.2 (L q)) ∧ ∃ ν : Measure ℝ,
        P.restrict {S | S.1.Nonempty} =
          (ν.prod (ProbabilityTheory.cond volume (cell (spacing m n)))).map L) ∧
    ((∀ᵐ S ∂P, S.1 = ∅ ∨ ∃ θ u, IsLat (spacing m n) θ u S) →
      energyPerParticle m n P = e m n)

end LJ.Gen
