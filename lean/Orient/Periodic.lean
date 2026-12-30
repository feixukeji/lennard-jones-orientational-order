import Orient.Statement
import LJExp.Pois

/-! Unrestricted grand canonical gas on an equilateral torus. `mQ` includes
the factorial, without the Poisson normalization. There is no hard core. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped ENNReal
namespace Orient

structure Period where
  L : ℝ
  angle : ℝ
  pos : 0 < L

namespace Period
def shift (p : Period) (v : ℤ × ℤ) := rotP p.angle (triPoint p.L v)
def domain (p : Period) := {x | ∃ s ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ico (0 : ℝ) 1,
  x = s • p.shift (1,0) + t • p.shift (0,1)}
def area (p : Period) := Real.sqrt 3 / 2 * p.L^2

/-- Cut to the central period before summing images. -/
def central (p : Period) (S : Config) := S.val ∩ p.domain
lemma central_finite (p : Period) (S : Config) : (p.central S).Finite := by
  apply (S.2 (‖p.shift (1,0)‖ + ‖p.shift (0,1)‖)).subset
  rintro x ⟨hx,s,hs,t,ht,rfl⟩
  refine ⟨hx,mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans ?_)⟩
  rw [norm_smul,norm_smul, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg ht.1]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hs.2.le)
    (mul_le_of_le_one_left (norm_nonneg _) ht.2.le)

def lift (p : Period) (S : Config) : Config :=
  ⟨⋃ x ∈ p.central S, range fun v => p.shift v + x, by
    intro r
    simp only [iUnion_inter]
    apply (p.central_finite S).biUnion
    intro x _
    have h := finite_lattice p.pos (A := Metric.closedBall 0 r) Metric.isBounded_closedBall
      ((rotP p.angle).symm x)
    refine (h.image fun v => p.shift v + x).subset ?_
    rintro _ ⟨⟨v,rfl⟩,hx⟩
    refine ⟨v,?_,rfl⟩
    change triPoint p.L v + _ ∈ Metric.closedBall 0 r
    rw [mem_closedBall_zero_iff, ← (rotP p.angle).norm_map, map_add,
      LinearIsometryEquiv.apply_symm_apply]
    exact mem_closedBall_zero_iff.mp hx⟩

def energy (p : Period) (m n : ℝ) (S : Config) :=
  (1/2 : ℝ) * ∑' x : p.central S,
    ∑' a : {a : p.central S × (ℤ × ℤ) // a ≠ (x,0)},
      Gen.V m n ‖x.val - (a.val.1.val + p.shift a.val.2)‖

def weight (p : Period) (m n β μ : ℝ) (S : Config) :=
  Real.exp (β * (μ * (p.central S).ncard - p.energy m n S))
def raw (p : Period) (m n β μ : ℝ) : Measure Config :=
  (mQ p.domain).withDensity (fun S => ENNReal.ofReal (p.weight m n β μ S))
def gas (p : Period) (m n β μ : ℝ) : Measure Config :=
  let W := p.raw m n β μ
  ((W univ)⁻¹ • W).map p.lift
end Period

open Classical in
def errorSq (ℓ q : ℝ) (S : Config) :=
  ∑' x : S.val, (Local.square 0 1).indicator (fun a =>
    if Good ℓ q S.val a then (sInf {u : ℝ | Good ℓ u S.val a})^2 else 0) x.val

def loss (ℓ q : ℝ) (s : ℕ) (P : Measure Config) :=
  (∫ S, N 0 S ∂P) - ∫ S, ‖avg s (h ℓ q 0) S‖ ∂P

/-- §9.2. One subsequence for all fixed integer squares and the local
error term. No claims about the conditional law of the modified gas. -/
def PeriodicLimit : Prop :=
  ∀ {m n β μ ℓ q : ℝ}, 6 ≤ n → n < m → 0 < β → 0 < ℓ → 0 < q → q < 1 →
    ∀ p : ℕ → Period, Tendsto (fun j => (p j).L) atTop atTop →
    ∃ (P : Measure Config) (φ : ℕ → ℕ), Exp.IsGibbs m n β μ P ∧ StrictMono φ ∧
      (∀ s : ℕ, 0 < s → Tendsto (fun j => loss ℓ q s ((p (φ j)).gas m n β μ))
        atTop (𝓝 (loss ℓ q s P))) ∧
      Tendsto (fun j => ∫ S, errorSq ℓ q S ∂(p (φ j)).gas m n β μ) atTop
        (𝓝 (∫ S, errorSq ℓ q S ∂P))

structure Window where
  m : ℝ
  n : ℝ
  lo : ℝ
  hi : ℝ
  hn : 6 ≤ n
  hm : n < m
  he : Gen.e m n < lo
  hi_ge : lo ≤ hi

def InWindow (w : Window) (t : ℝ) := 1 < t ∧ Exp.muT w.m w.n t ∈ Icc w.lo w.hi

/-- Inputs attributed to SH §11 in §9.2. A separate obligation from the
periodic limit. In particular the spacing here is the zero-temperature one. -/
def StarEstimate : Prop :=
  ∀ w : Window, ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q, 0 < q → q ≤ q₀ →
    ∃ ρ K β₀ : ℝ, 0 < ρ ∧ 0 < K ∧ 0 < β₀ ∧
      ∀ β, β₀ ≤ β → ∀ t, InWindow w t →
      ∀ P, Exp.IsGibbs w.m w.n β (Exp.muT w.m w.n t) P →
      ρ ≤ (∫ S, N 0 S ∂P) ∧ (∫ S, errorSq (ell w.m w.n t) q S ∂P) ≤ K/β

/-- §9.1 output, absorbing the exponential and log²β/β² into 1/β. -/
def FiniteOrder : Prop :=
  ∀ w : Window, ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q, 0 < q → q ≤ q₀ →
    ∃ C β₀ : ℝ, 0 < C ∧ 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∀ t, InWindow w t →
      let ℓ := ell w.m w.n t
      ∃ (p : ℕ → Period) (bad : ℕ → ℝ), Tendsto (fun j => (p j).L) atTop atTop ∧
        Tendsto bad atTop (𝓝 0) ∧ ∀ s : ℕ, 0 < s → ∀ᶠ j in atTop,
          let P := (p j).gas w.m w.n β (Exp.muT w.m w.n t)
          loss ℓ q s P ≤ C * ((∫ S, errorSq ℓ q S ∂P) + 1/β + bad j)

end Orient
