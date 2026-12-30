import SunHu.Selection

/-!
Theorem 1.1 of Sun and Hu (27 December 2026), in the notation
of the paper. All coefficients are real. Convergence of the complex
correlation is imposed before taking its quotient by the count limit.
-/
open LJ LJ.Local LJ.LowStatement MeasureTheory Filter Topology
noncomputable section
namespace SunHu

/-- The two limits in (1.2), with the optional preferred orientation
required of the very same Gibbs law. -/
def OrderAt (p : Powers) (q β μ C c : ℝ) : Prop :=
  ∃ P : Measure Config, GibbsState p.m p.n β μ P ∧ Stationary P ∧
    ∃ a d : ℝ,
      Tendsto (corr P (h (p.spacing μ) q)) (Bornology.cobounded Plane) (𝓝 (a:ℂ)) ∧
      Tendsto (numberCorr P) (Bornology.cobounded Plane) (𝓝 d) ∧
      c ≤ d ∧ 1 - C/β ≤ a/d ∧ a/d ≤ 1 ∧
      0 < (∫ X, N X ∂P) ∧
      1 - C/β ≤ ‖∫ X, h (p.spacing μ) q X ∂P‖ / (∫ X, N X ∂P)

/-- Icc lo hi ranges over all nonempty compact intervals above e. -/
def InRange (p : Powers) (lo hi q : ℝ) : Prop :=
  ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
    ∀ β ≥ β₀, ∀ μ ∈ Set.Icc lo hi, OrderAt p q β μ C c

def Theorem11 : Prop :=
  ∀ (p : Powers) (lo hi : ℝ), p.e < lo → lo ≤ hi →
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q ∈ Set.Ioc (0:ℝ) q₀, InRange p lo hi q

/-- (9.3) in the per-square-sum formulation. Only the upper limit at
infinity is used. A finite number of exceptional s is harmless. -/
def BlockEstimate (P : Measure Config) (l q err : ℝ) : Prop :=
  ∀ᶠ s : ℕ in atTop,
    (∫ X, N X ∂P) - (∫ X, ‖fieldAvg (h l q) s X‖ ∂P) ≤ err

/-- The part upstream of §9.4. No observable correlation limit,
preferred phase or conclusion about rotational symmetry is assumed. -/
def BlockInput (p : Powers) (lo hi q : ℝ) : Prop :=
  ∃ K c β₀ : ℝ, 0 < K ∧ 0 < c ∧ 0 < β₀ ∧ ∀ β ≥ β₀, ∀ μ ∈ Set.Icc lo hi,
    ∃ P : Measure Config, GibbsState p.m p.n β μ P ∧ TailStationary P ∧
      c ≤ (∫ X, N X ∂P) ∧ BlockEstimate P (p.spacing μ) q (K / β)

end SunHu
