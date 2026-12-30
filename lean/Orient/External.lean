import Orient.Statement
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-! Finite-dimensional replacement lemmas. These are goals, not instances. -/
open MeasureTheory Set LJ LJ.Local
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Orient

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
def dilation (a : Plane) (r : ℝ) (θ : ℝ) (D : Set Plane) :=
  (fun x => a + r • rotP θ x) '' D

def FixedShape (D : Set Plane) : Prop :=
  Bornology.IsBounded D ∧ IsConnected D ∧ ∃ k : ℕ, ∃ U : Fin k → Set Plane,
    D = ⋃ i, U i ∧ ∀ i, IsOpen (U i) ∧ Convex ℝ (U i)

def strain (A : Plane →L[ℝ] Plane) :=
  ⨅ θ : ℝ, ‖A - (rotP θ).toContinuousLinearEquiv.toContinuousLinearMap‖ ^ 2

/-- FJM only for Lipschitz maps on fixed shapes (also finite covers of
interior parts of annuli). The operator norm is equivalent to Frobenius. -/
def Rigidity : Prop :=
  ∀ D, FixedShape D → ∃ C : ℝ, 0 < C ∧ ∀ a r θ, 0 < r →
    let U := dilation a r θ D
    ∀ f : Plane → Plane, (∃ K, LipschitzOnWith K f U) →
    ∃ φ, (∫ x in U, ‖fderiv ℝ f x -
      (rotP φ).toContinuousLinearEquiv.toContinuousLinearMap‖ ^ 2) ≤
      C * ∫ x in U, strain (fderiv ℝ f x)

/-- The only topological existence result used for coverage in 2.2. A
planar Sperner argument or winding number suffices. -/
def DiscFixedPoint : Prop :=
  ∀ (x : Plane) (r : ℝ), 0 ≤ r → ∀ f : Plane → Plane,
    ContinuousOn f (Metric.closedBall x r) →
    MapsTo f (Metric.closedBall x r) (Metric.closedBall x r) →
    ∃ y ∈ Metric.closedBall x r, f y = y

variable {d e k : ℕ}
def SmoothEnergy (K : Vec d → ℝ) : Prop :=
  ContDiff ℝ 2 K ∧ ∃ a b : ℝ, 0 < a ∧ ∀ x v,
    a * ‖v‖^2 ≤ fderiv ℝ (fderiv ℝ K) x v v ∧
    fderiv ℝ (fderiv ℝ K) x v v ≤ b * ‖v‖^2

def Boltzmann (K : Vec d → ℝ) (P : Measure (Vec d)) : Prop :=
  IsProbabilityMeasure P ∧ ∃ Z : ℝ, 0 < Z ∧
    P = volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-K x) / Z))

/-- Regularize the walls first. Dual form avoids a choice of matrix inverse.
The exact Hessian is needed for the Schur complement in Appendix B. -/
def BrascampLieb : Prop :=
  ∀ d (K : Vec d → ℝ), SmoothEnergy K → ∀ P, Boltzmann K P →
    ∀ f : Vec d → ℝ, ContDiff ℝ 1 f → MemLp f 2 P →
    ∀ g : Vec d → ℝ, Integrable g P →
    (∀ x v, (fderiv ℝ f x v)^2 ≤ g x * (fderiv ℝ (fderiv ℝ K) x v v)) →
    (∀ x, 0 ≤ g x) →
    (∫ x, (f x - ∫ y, f y ∂P)^2 ∂P) ≤ ∫ x, g x ∂P

def Coupled (P : Measure (Vec d)) (Q : Measure (Vec e)) (J : Measure (Vec d × Vec e)) :=
  J.map Prod.fst = P ∧ J.map Prod.snd = Q

/-- Only the quadratic stationary tests in (B), with the mass and tilt
included in K and L. A synchronous Euler scheme and a limit suffice. -/
def CommonNoise : Prop :=
  ∀ d e k (K : Vec d → ℝ) (L : Vec e → ℝ), SmoothEnergy K → SmoothEnergy L →
    ∀ P Q, Boltzmann K P → Boltzmann L Q →
    ∀ (A : Vec k →ₗᵢ[ℝ] Vec d) (B : Vec k →ₗᵢ[ℝ] Vec e),
    ∃ J, Coupled P Q J ∧ ∀ u : Vec k,
      (∫ z, (⟪A u, z.1⟫ - ⟪B u, z.2⟫) *
        (fderiv ℝ K z.1 (A u) - fderiv ℝ L z.2 (B u)) ∂J) = 0

def HasEntropy (P : Measure (Vec d)) (H : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ MemLp id 2 P ∧ ∃ p : Vec d → ℝ,
    Measurable p ∧ (∀ x, 0 ≤ p x) ∧ P = volume.withDensity (fun x => ENNReal.ofReal (p x)) ∧
    Integrable (fun x => Real.log (p x)) P ∧ H = - ∫ x, Real.log (p x) ∂P

def cost (J : Measure (Vec d × Vec d)) := ∫ z, ‖z.1 - z.2‖^2 ∂J
def mix (A : Vec d →L[ℝ] Vec d) (z : Vec d × Vec d) :=
  (2 : ℝ)⁻¹ • (z.1 + z.2 + A (z.1 - z.2))

def interpolate (t : ℝ) (z : Vec d × Vec d) := (1-t) • z.1 + t • z.2

/-- Lemma 7.2 on the strip, after whitening. An optimal coupling with the
midpoint entropy inequality suffices; no global smooth transport map is needed.
The same coupling works for both signs. A=0 gives the transport bound by
the Gibbs variational inequality. The last clause, for one and the same
coupling at all interpolation parameters, is used for (C), entropygradient. -/
def MidpointTransport : Prop :=
  ∀ d (P Q : Measure (Vec d)) H K, HasEntropy P H → HasEntropy Q K →
    ∀ A : Vec d →L[ℝ] Vec d, ‖A‖ < 1 →
    ∃ J, Coupled P Q J ∧ (∀ J', Coupled P Q J' → cost J ≤ cost J') ∧
      (∃ H' K', HasEntropy (J.map (mix A)) H' ∧ HasEntropy (J.map (mix (-A))) K' ∧
        H + K ≤ H' + K') ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∃ h, HasEntropy (J.map (interpolate t)) h ∧ (1-t)*H+t*K ≤ h

end Orient
