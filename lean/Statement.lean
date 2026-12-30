import LJExp.Defs
import LJLocal.HexExact
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Kernel.Defs

/-!
# Long-range orientational order in two-dimensional Lennard–Jones crystals

The plane is `EuclideanSpace ℝ (Fin 2)`. A configuration is a locally finite set.
`LJ.Local.square` is half open at its upper endpoints. `LJ.Gen.V m n` is the
normalized potential `(n r^(-m) - m r^(-n))/(m-n)`. Only distinct particles
interact. `LJ.Exp.ell` and `LJ.Exp.muT` use the lattice constants in (1.1).

`LJ.Exp.IsGibbs` (LJExp/Defs.lean) requires a probability measure, a finite
normalizer almost surely for each square, and the DLR identity for all
nonnegative measurable tests. The equality with the tempered specification
in the range of the theorem is proved in Order/Gibbs.lean.
-/
noncomputable section
open MeasureTheory Filter Topology Set LJ LJ.Local LJ.Exp
open scoped ComplexConjugate
namespace Orient

def near (ℓ : ℝ) (x y : Plane) : Prop := y ≠ x ∧ ‖y - x‖ ≤ 13 / 10 * ℓ

def err (ℓ : ℝ) (p : Plane) : ℝ := |‖p‖ ^ 2 / ℓ ^ 2 - 1|

/-- The six turns are positive. For small q the twelve tests force each turn
to be near π/3, hence the tuple makes exactly one circuit. -/
def Good (ℓ q : ℝ) (X : Set Plane) (x : Plane) : Prop :=
  x ∈ X ∧ ∃ v : Fin 6 → Plane, Function.Injective v ∧
    (∀ i, v i ∈ X ∧ near ℓ x (v i)) ∧
    (∀ y ∈ X, near ℓ x y → ∃ i, v i = y) ∧
    ∀ i, err ℓ (v i - x) ≤ q ∧ err ℓ (v (i+1) - v i) ≤ q ∧
      0 < Local.cross (v i - x) (v (i+1) - x)

def bond (p : Plane) : ℂ := ((⟨p 0, p 1⟩ : ℂ) / (‖p‖ : ℂ)) ^ 6

open Classical in
def mark (ℓ q : ℝ) (X : Set Plane) (x : Plane) : ℂ :=
  if Good ℓ q X x then
    (∑' y : X, if near ℓ x y then bond (y.val - x) else 0) / 6
  else 0

def G (ℓ q : ℝ) (B : Set Plane) (S : Config) : ℂ :=
  ∑' x : S.1, B.indicator (mark ℓ q S.1) x.val

def count (B : Set Plane) (S : Config) : ℝ := (S.meas B).toReal

def tr {E : Type} (f : Config → E) (y : Plane) (S : Config) := f (S.shift (-y))
def h (ℓ q : ℝ) := tr (G ℓ q (Local.square 0 1))
def N := tr (count (Local.square 0 1))

/-- The n² disjoint unit squares in D_n. -/
def grid (i : ℕ × ℕ) : Plane := !₂[(i.1 : ℝ), (i.2 : ℝ)]
def tiles (s : ℕ) := Finset.range s ×ˢ Finset.range s
def avg {E : Type} [AddCommGroup E] [Module ℝ E] (s : ℕ) (f : Config → E) (S : Config) :=
  ((s : ℝ)^2)⁻¹ • ∑ i ∈ tiles s, tr f (grid i) S

def rotate (θ : ℝ) (S : Config) : Config :=
  ⟨rotP θ '' S.1, fun r => ((S.2 r).image (rotP θ)).subset (by
    rintro _ ⟨⟨x, hx, rfl⟩, hb⟩
    exact ⟨x, ⟨hx, by simpa [mem_closedBall_zero_iff] using hb⟩, rfl⟩)⟩

def Broken (P : Measure Config) : Prop := ∃ θ, P.map (rotate θ) ≠ P

def far : Filter Plane := comap (fun y : Plane => ‖y‖) atTop

def Order (ℓ q β C c : ℝ) (P : Measure Config) : Prop :=
  (∃ H D : ℝ,
    Tendsto (fun y => ∫ S, conj (h ℓ q 0 S) * h ℓ q y S ∂P) far (𝓝 (H : ℂ)) ∧
    Tendsto (fun y => ∫ S, N 0 S * N y S ∂P) far (𝓝 D) ∧
    c ≤ D ∧ 1 - C / β ≤ H / D ∧ H / D ≤ 1) ∧
  0 < (∫ S, N 0 S ∂P) ∧
  1 - C / β ≤ ‖∫ S, h ℓ q 0 S ∂P‖ / (∫ S, N 0 S ∂P) ∧ Broken P

/-- Both conclusions on the *same* Gibbs state. The variable t is t°.
The interval may be a singleton. -/
def Main : Prop :=
  ∀ m n : ℝ, 6 ≤ n → n < m → ∀ lo hi : ℝ, Gen.e m n < lo → lo ≤ hi →
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ →
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ μ ∈ Icc lo hi,
      ∃ t : ℝ, 1 < t ∧ Exp.muT m n t = μ ∧
      ∃ P, Exp.IsGibbs m n β μ P ∧ Stationary P ∧ Order (ell m n t) q β C c P

@[instance_reducible] def extField (i : ℕ) := MeasurableSpace.comap
  (fun S : Config => S.out (Metric.closedBall 0 (i : ℝ))) inferInstance
@[instance_reducible] def tail := ⨅ i, extField i

def marked (b : Config → Plane → ℂ) (y : Plane) (S : Config) : ℂ :=
  ∑' x : S.val, (Local.square y 1).indicator (b S) x.val

def Compatible (ℓ q : ℝ) (b : Config → Plane → ℂ) : Prop :=
  Measurable (Function.uncurry b) ∧
  (∀ S x, x ∈ S.val → ‖b S x‖ ≤ 1) ∧
  (∀ S x, Good ℓ q S.val x → b S x = mark ℓ q S.val x) ∧
  (∀ S x a, x ∈ S.val → b (S.shift a) (x + a) = b S x) ∧
  (∃ R : ℝ, 0 ≤ R ∧ ∀ (S T : Config) (x : Plane), x ∈ S.val →
    (∀ y, ‖y - x‖ ≤ R → (y ∈ S.val ↔ y ∈ T.val)) → b S x = b T x)

/-- The conditional law is a single probability kernel, with simultaneous
translation invariance for almost every sample. -/
def TailLaw (P : Measure Config) : Prop :=
  ∃ K : @ProbabilityTheory.Kernel Config Config tail inferInstance,
    ProbabilityTheory.IsMarkovKernel K ∧
    (∀ f : Config → ℝ, Integrable f P → P[f | tail] =ᵐ[P] fun S => ∫ T, f T ∂K S) ∧
    ∀ᵐ S ∂P, Stationary (K S)

/-- Corollary 9.1, with arbitrary, independently chosen test functions. -/
def NoPosition (P : Measure Config) : Prop :=
  TailLaw P ∧ ∀ φ ψ : Plane → ℝ, Continuous φ → HasCompactSupport φ →
    Continuous ψ → HasCompactSupport ψ →
    Tendsto (fun y : Plane => ∫ S, (∑' x : S.val, φ x.val) *
      (∑' x : S.val, ψ (x.val - y)) ∂P) far
      (𝓝 ((∫ S, (P[N 0 | tail] S)^2 ∂P) * (∫ x, φ x) * (∫ x, ψ x)))

/-- The two limits and the uniform count lower bound in (1.2).
This statement by itself allows zero orientational correlation. -/
def UniformLimits : Prop :=
  ∀ m n : ℝ, 6 ≤ n → n < m → ∀ lo hi : ℝ, Gen.e m n < lo → lo ≤ hi →
    ∃ c β₀ : ℝ, 0 < c ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ μ ∈ Icc lo hi,
      ∃ t : ℝ, 1 < t ∧ Exp.muT m n t = μ ∧
      (∃ P, Exp.IsGibbs m n β μ P) ∧
      ∀ P, Exp.IsGibbs m n β μ P → Stationary P ∧ NoPosition P ∧
        0 < (∫ S, N 0 S ∂P) ∧ ∀ q : ℝ,
        ∃ H D : ℝ,
          Tendsto (fun y => ∫ S, conj (h (ell m n t) q 0 S) * h (ell m n t) q y S ∂P)
            far (𝓝 (H : ℂ)) ∧
          Tendsto (fun y => ∫ S, N 0 S * N y S ∂P) far (𝓝 D) ∧
          c ≤ D ∧ 0 ≤ H / D ∧ H / D ≤ 1

/-- The extension after Theorem 1.1. Rotation covariance of the other
mark is unnecessary for its two bounds. -/
def Other (ℓ q β C c : ℝ) (P : Measure Config) : Prop :=
  ∀ b, Compatible ℓ q b →
  ∃ H D : ℝ,
    Tendsto (fun y => ∫ S, conj (marked b 0 S) * marked b y S ∂P) far (𝓝 (H : ℂ)) ∧
    Tendsto (fun y => ∫ S, N 0 S * N y S ∂P) far (𝓝 D) ∧
    c ≤ D ∧ 1 - C/β ≤ H/D ∧ H/D ≤ 1 ∧
    1 - C/β ≤ ‖∫ S, marked b 0 S ∂P‖ / (∫ S, N 0 S ∂P)

def Full : Prop :=
  ∀ m n : ℝ, 6 ≤ n → n < m → ∀ lo hi : ℝ, Gen.e m n < lo → lo ≤ hi →
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ →
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ μ ∈ Icc lo hi,
      ∃ t : ℝ, 1 < t ∧ Exp.muT m n t = μ ∧
      ∃ P, Exp.IsGibbs m n β μ P ∧ Stationary P ∧ Order (ell m n t) q β C c P ∧
        NoPosition P ∧ Other (ell m n t) q β C c P

end Orient
