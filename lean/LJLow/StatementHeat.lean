import LJLow.StatementWalls
import LJLow.StatementPressure

/-!
# Theorems 1.6 and 1.7: the specific heat, statements

`specHeat T Λ U = β² Var_β(U) / N` with `β = 1/T` is the potential part of the specific heat per particle.  The limits
`T → 0` after `k → ∞` are written out with `ε`; `N k` is the number of particles in the container `Λ k`.
-/

open MeasureTheory Set Filter Topology

namespace LJ.LowStatement

open LJ Local

/-- The variance of the energy. -/
noncomputable def variance (β : ℝ) (Λ : Set Plane) {N : ℕ} (U : (Fin N → Plane) → ℝ) : ℝ :=
  mean β Λ U fun x => (U x - mean β Λ U U) ^ 2

/-- The specific heat per particle, `β² Var_β(U)/N` with `β = 1/T`. -/
noncomputable def specHeat (T : ℝ) (Λ : Set Plane) {N : ℕ} (U : (Fin N → Plane) → ℝ) : ℝ :=
  (1 / T) ^ 2 * variance (1 / T) Λ U / N

section
variable (Λ : ℕ → Set Plane) {N : ℕ → ℕ} (U : ∀ k, (Fin (N k) → Plane) → ℝ)

/-- `specHeat` is the derivative of the mean energy per particle with respect to the temperature, and it is continuous. -/
def HeatDerivative : Prop := ∀ᶠ k in atTop, ContinuousOn (fun T => specHeat T (Λ k) (U k)) (Ioi 0) ∧
  ∀ T : ℝ, 0 < T → HasDerivAt (fun T => mean (1 / T) (Λ k) (U k) (U k) / N k) (specHeat T (Λ k) (U k)) T

/-- The lower limit of the specific heat is at least one. -/
def HeatLower : Prop := ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, 0 < T → T ≤ T₀ → ∀ᶠ k in atTop,
  1 - ε ≤ specHeat T (Λ k) (U k)

/-- The mean value of the specific heat over `[T, lam T]` tends to one. -/
def HeatAverage : Prop := ∀ lam : ℝ, 1 < lam → ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, 0 < T → T ≤ T₀ →
  ∀ᶠ k in atTop, |1 / ((lam - 1) * T) * (∫ t in T..lam * T, specHeat t (Λ k) (U k)) - 1| ≤ ε

/-- The mean value of `|specHeat - 1|` over `[T, lam T]` tends to zero. -/
def HeatMean : Prop := ∀ lam : ℝ, 1 < lam → ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, 0 < T → T ≤ T₀ →
  ∀ᶠ k in atTop, 1 / ((lam - 1) * T) * (∫ t in T..lam * T, |specHeat t (Λ k) (U k) - 1|) ≤ ε

/-- The temperatures in `[T, lam T]` at which the specific heat differs by more than `η` from one form a set of measure at
most `η T`. -/
def HeatMeasure : Prop := ∀ lam : ℝ, 1 < lam → ∀ η : ℝ, 0 < η → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, 0 < T → T ≤ T₀ →
  ∀ᶠ k in atTop, volume {t | t ∈ Icc T (lam * T) ∧ η < |specHeat t (Λ k) (U k) - 1|} ≤ ENNReal.ofReal (η * T)

end

/-- The formula before Theorem 1.6 (`eq:cvavg`): the average of the specific heat for frozen boundary conditions and all admissible containers. -/
def FrozenHeatAverage : Prop := ∀ m n ℓ : ℝ, 2 < n → n < m → 0 < ℓ → ℓ ≤ Gen.spacing m n →
  ∀ S : ℕ → Finset (ℤ × ℤ), Regular ℓ S → ∀ Λ : ℕ → Set Plane, (∀ k, FrozenBox ℓ (S k) (Λ k)) →
    HeatDerivative Λ (N := fun k => (S k).card) (fun k => frozenEnergy m n ℓ (S k)) ∧
    HeatAverage Λ (N := fun k => (S k).card) (fun k => frozenEnergy m n ℓ (S k))

/-- **Theorem 1.6 (a)**: the lower bound for the variance, if the mobile particles may move in all of `voronoiUnion ℓ S`. -/
def FrozenHeatLower : Prop := ∀ m n ℓ : ℝ, 2 < n → n < m → 0 < ℓ → ℓ ≤ Gen.spacing m n →
  (∀ η : ℝ, 0 < η → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∃ r C : ℝ, ∀ S : Finset (ℤ × ℤ), S.Nonempty →
    (1 - η) * S.card - C * (boundary ℓ r S).card ≤
      β ^ 2 * variance β (voronoiUnion ℓ S) (N := S.card) (frozenEnergy m n ℓ S)) ∧
  ∀ S : ℕ → Finset (ℤ × ℤ), Regular ℓ S →
    HeatLower (fun k => voronoiUnion ℓ (S k)) (N := fun k => (S k).card) (fun k => frozenEnergy m n ℓ (S k))

/-- **Theorem 1.6 (b)**: the specific heat is close to one for most temperatures. -/
def FrozenHeatMean : Prop := ∀ m n ℓ : ℝ, 2 < n → n < m → 0 < ℓ → ℓ ≤ Gen.spacing m n →
  ∀ S : ℕ → Finset (ℤ × ℤ), Regular ℓ S →
    HeatMean (fun k => voronoiUnion ℓ (S k)) (N := fun k => (S k).card) (fun k => frozenEnergy m n ℓ (S k)) ∧
    HeatMeasure (fun k => voronoiUnion ℓ (S k)) (N := fun k => (S k).card) (fun k => frozenEnergy m n ℓ (S k))

/-- **Theorem 1.6 (c)**: small systems, for all admissible containers. -/
def FrozenHeatSmall : Prop := ∀ m n ℓ : ℝ, 2 < n → n < m → 0 < ℓ → ℓ ≤ Gen.spacing m n → ∀ κ : ℝ, 1 ≤ κ → ∃ c : ℝ, 0 < c ∧
  ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, 0 < T → T ≤ T₀ → ∀ S : Finset (ℤ × ℤ), S.Nonempty →
    (S.card : ℝ) ≤ c * (1 / T) ^ (1 / 15 : ℝ) → (∀ p ∈ S, ∀ q ∈ S, ‖triPoint ℓ p - triPoint ℓ q‖ ≤ κ * √S.card) →
    ∀ Λ : Set Plane, FrozenBox ℓ S Λ →
      |specHeat T Λ (N := S.card) (frozenEnergy m n ℓ S) - 1| ≤ ε ∧
      |1 / T * mean (1 / T) Λ (N := S.card) (frozenEnergy m n ℓ S)
        (fun x => frozenEnergy m n ℓ S x - crystalEnergy m n ℓ S) / S.card - 1| ≤ ε

/-- **Theorem 1.7**, periodic boundary conditions. -/
def PeriodicHeat : Prop := ∀ m n ℓ : ℝ, 2 < n → n < m → 0 < ℓ → ℓ ≤ Gen.spacing m n →
  ∀ Γ : ℕ → AddSubgroup (ℤ × ℤ), (∀ k, (Γ k).index ≠ 0) →
    (∀ R : ℝ, ∀ᶠ k in atTop, ∀ p ∈ Γ k, p ≠ 0 → R ≤ ‖triPoint ℓ p‖) →
    ∀ Λ : ℕ → Set Plane, (∀ k, TorusCell ℓ (Γ k) (Λ k)) →
      HeatDerivative Λ (N := fun k => (Γ k).index) (fun k => torusEnergy m n ℓ (Γ k)) ∧
      HeatLower Λ (N := fun k => (Γ k).index) (fun k => torusEnergy m n ℓ (Γ k)) ∧
      HeatMean Λ (N := fun k => (Γ k).index) (fun k => torusEnergy m n ℓ (Γ k)) ∧
      HeatMeasure Λ (N := fun k => (Γ k).index) (fun k => torusEnergy m n ℓ (Γ k))

/-- **Theorem 1.7**, hard walls at a density `ρ ≤ ρ₀`. -/
def HardWallHeat : Prop := ∀ m n ρ k : ℝ, 2 < n → n < m → 0 < ρ → ρ ≤ rhoGround m n → 0 < k →
  ∀ Λ : ℕ → Set Plane, (∀ N, 1 ≤ N → HardBox ρ k N (Λ N)) →
    HeatDerivative Λ (N := fun N => N) (fun _ => Gen.energy m n) ∧
    HeatLower Λ (N := fun N => N) (fun _ => Gen.energy m n) ∧
    HeatMean Λ (N := fun N => N) (fun _ => Gen.energy m n) ∧
    HeatMeasure Λ (N := fun N => N) (fun _ => Gen.energy m n)

end LJ.LowStatement