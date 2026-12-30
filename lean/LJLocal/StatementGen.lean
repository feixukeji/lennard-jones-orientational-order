import LJ.Statement
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# All exponents `2 < n < m`: statements

Theorems 1.3 (a), (b), 1.4, 1.5 and Corollary 7.6 for the potentials
`V(r) = (n r^{-m} - m r^{-n}) / (m - n)`, `m` and `n` real.  Only Mathlib notions and `Plane`,
`triPoint`, `PeriodicConfig` of `LJ/Statement.lean` are used.
-/

open Filter Topology

namespace LJ.Gen

open LJ

/-- The potential with exponents `m > n`; its minimum is `-1`, at `r = 1`. -/
noncomputable def V (m n r : ℝ) : ℝ := (n * r ^ (-m) - m * r ^ (-n)) / (m - n)

/-- `Z(s) = ∑_{v ∈ A₂ \ 0} |v|^{-s}`. -/
noncomputable def Z (s : ℝ) : ℝ := ∑' p : {p : ℤ × ℤ // p ≠ 0}, ‖triPoint 1 p.1‖ ^ (-s)

/-- The optimal spacing `a = (Z(m) / Z(n))^{1/(m-n)}`. -/
noncomputable def spacing (m n : ℝ) : ℝ := (Z m / Z n) ^ (1 / (m - n))

/-- `e = ½ ∑_{v ∈ a A₂ \ 0} V(|v|)`. -/
noncomputable def e (m n : ℝ) : ℝ :=
  (1 / 2) * ∑' p : {p : ℤ × ℤ // p ≠ 0}, V m n ‖triPoint (spacing m n) p.1‖

/-- `∑_{i<j} V(|x_i - x_j|)`. -/
noncomputable def energy (m n : ℝ) {N : ℕ} (x : Fin N → Plane) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, V m n (dist (x i) (x j))

/-- `δ(x) = E(x) - e N`. -/
noncomputable def excess (m n : ℝ) {N : ℕ} (x : Fin N → Plane) : ℝ := energy m n x - N * e m n

/-- Infimum of the energy over configurations of `N` distinct points. -/
noncomputable def minEnergy (m n : ℝ) (N : ℕ) : ℝ :=
  sInf ((fun x : Fin N → Plane => energy m n x) '' {x | Function.Injective x})

/-- Theorem 1.3 (a). -/
def GroundStates : Prop :=
  ∀ m n : ℝ, 2 < n → n < m →
    (∀ N : ℕ, 1 ≤ N → ∀ x : Fin N → Plane, Function.Injective x → N * e m n < energy m n x) ∧
    Tendsto (fun N : ℕ => minEnergy m n N / N) atTop (𝓝 (e m n))

/-- Definition 1.1: the point `x i` is `(R, ε)`-regular with respect to `a A₂`. -/
def Regular (a R ε : ℝ) {ι : Type*} (x : ι → Plane) (i : ι) : Prop :=
  ∃ Q : Plane ≃ₗᵢ[ℝ] Plane, ∃ π : ℤ × ℤ → ι,
    (∀ p, ‖triPoint a p‖ ≤ R + a → ‖x (π p) - x i - Q (triPoint a p)‖ ≤ min ε (a / 4)) ∧
    (∀ j, ‖x j - x i‖ ≤ R → ∃ p, ‖triPoint a p‖ ≤ R + a ∧ π p = j)

/-- Number of `(R, ε)`-defective points. -/
noncomputable def nDefective (a R ε : ℝ) {N : ℕ} (x : Fin N → Plane) : ℕ :=
  Nat.card {i : Fin N // ¬ Regular a R ε x i}

/-- Theorem 1.4.  The constant is `K max(R, a)⁶ ε⁻²`. -/
def LocalOrder : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∃ K : ℝ, 0 < K ∧
    ∀ R ε : ℝ, 0 < R → 0 < ε → ε ≤ spacing m n / 4 →
      ∀ (N : ℕ) (x : Fin N → Plane), Function.Injective x →
        (nDefective (spacing m n) R ε x : ℝ) ≤
          K * max R (spacing m n) ^ 6 * (ε ^ 2)⁻¹ * excess m n x

/-- The order `Σ_n(N)` of the surface energy. -/
noncomputable def surf (n : ℝ) (N : ℕ) : ℝ :=
  if n < 3 then (N : ℝ) ^ (2 - n / 2) else if n = 3 then Real.sqrt N * Real.log N else Real.sqrt N

/-- Theorem 1.5. -/
def SurfaceEnergy : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    (∀ x : Fin N → Plane, Function.Injective x → c * surf n N ≤ excess m n x) ∧
    minEnergy m n N - N * e m n ≤ C * surf n N

/-- Corollary 7.6.  `T k` is the trace of `X` on the disc of radius `M k`. -/
def InfiniteConfigurations : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ R ε : ℝ, 0 < R → 0 < ε →
    ∀ (X : Set Plane) (M : ℕ → ℝ) (T : ℕ → Finset Plane),
    (∀ k, (T k : Set Plane) = X ∩ Metric.closedBall 0 (M k)) →
    (∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop,
      excess m n (fun i : Fin (T k).card => ((T k).equivFin.symm i).1) ≤ η * (T k).card) →
    ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop,
      (Nat.card {y : Plane // ∃ h : y ∈ X, y ∈ T k ∧
          ¬ Regular (spacing m n) R ε (Subtype.val : X → Plane) ⟨y, h⟩} : ℝ) ≤ η * (T k).card

/-- Energy per particle of a periodic configuration. -/
noncomputable def perEnergy (m n : ℝ) (C : PeriodicConfig) : ℝ :=
  (2 * (C.n : ℝ))⁻¹ *
    ∑ i, ∑' X : {X : Plane // X ∈ C.carrier ∧ X ≠ C.pts i}, V m n (dist (C.pts i) X.1)

/-- Theorem 1.3 (b). -/
def PeriodicGround : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ C : PeriodicConfig, e m n ≤ perEnergy m n C ∧
    (perEnergy m n C = e m n ↔
      ∃ φ : Plane ≃ᵢ Plane, C.carrier = φ '' Set.range (triPoint (spacing m n)))

end LJ.Gen
