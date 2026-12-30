import Orient.Periodic

/-! §2.1. Labelled lifts for differentiation; an unordered set of pairs
(position, set of dyadic exponents carrying 1) for evaluation. -/
noncomputable section
open MeasureTheory Set LJ LJ.Local
open scoped Classical
namespace Orient

abbrev Bits := Finset ℕ
abbrev Cloud := Finset (Plane × Bits)
def points (X : Cloud) : Config :=
  ⟨Prod.fst '' (X : Set (Plane × Bits)),fun _ =>
    (X.finite_toSet.image Prod.fst).subset inter_subset_left⟩
def plain (S : Config) (p : Period) : Cloud :=
  (p.central_finite S).toFinset.image fun x => (x,∅)
def Period.wrap (p : Period) (x : Plane) :=
  if h : ∃ y ∈ p.domain, ∃ v, x = y + p.shift v then h.choose else x
def rep : Option Period → Plane → Plane
  | none => id
  | some p => p.wrap
def sepDist : Option Period → Plane → Plane → ℝ
  | none,x,y => ‖x-y‖
  | some p,x,y => ⨅ v, ‖x-y + p.shift v‖
def separated (p : Option Period) (η : ℝ) (X : Cloud) :=
  ∀ a ∈ X, ∀ b ∈ X, a ≠ b → η < sepDist p a.1 b.1

abbrev Correction := Option Period → Cloud → ℝ
abbrev Op (k : ℕ) := Fin k × Option (Fin 2)
def mixed {k} : List (Op k) →
    ((Fin k → Plane) → Finset (Fin k) → ℝ) → (Fin k → Plane) → Finset (Fin k) → ℝ
  | [], f => f
  | (i,none)::l,f => fun x A => mixed l f x A - mixed l f x (A.erase i)
  | (i,some d)::l,f => fun x A =>
      deriv (fun t : ℝ => mixed l f (Function.update x i
        (x i + t • EuclideanSpace.single d (1 : ℝ))) A) 0

def sector {k} (p : Option Period) (U : Correction) (σ : Fin k → Bits)
    (x : Fin k → Plane) (A : Finset (Fin k)) :=
  U p (A.image fun i => (rep p (x i),σ i))

def allowed {k r} (η : ℝ) (p : Option Period) (x : Fin k → Plane) (o : Fin r → Op k) :=
  (∀ i j, i ≠ j → η < sepDist p (x i) (x j)) ∧
  ∀ i j, i ≠ j → (o i).1 = (o j).1 → (o i).2 ≠ none

/-- Orient every spanning tree towards vertex 0. -/
def tree {k r} (p : Option Period) (x : Fin k → Plane) (o : Fin r → Op k) :=
  ∑ f : Fin r → Fin r, if (∀ i, (i.val = 0 → f i = i) ∧ (f^[r] i).val = 0)
    then ∏ i, if i.val = 0 then (1 : ℝ) else
      ((1 + sepDist p (x (o i).1) (x (o (f i)).1)) ^ 6)⁻¹ else 0

def opBound (η L : ℝ) (U : Correction) (r : ℕ) (b : ℝ) (plane : Bool := true) :=
  ∀ p : Option Period, (match p with | none => plane = true | some a => L ≤ a.L) →
    ∀ k (x : Fin k → Plane) (σ : Fin k → Bits) (o : Fin r → Op k), allowed η p x o →
      |mixed (List.ofFn o) (sector p U σ) x Finset.univ| ≤ b * tree p x o

def volBound (η L : ℝ) (U : Correction) (b : ℝ) :=
  ∀ p : Period, L ≤ p.L → ∀ z r, 8*r ≤ p.L →
    ∀ k (x : Fin k → Plane) (σ : Fin k → Bits) (o : Op k),
      (∀ i, x i ∈ Metric.closedBall z r) →
      (∀ i j, i ≠ j → η < ‖x i - x j‖) →
      |mixed [o] (sector (some p) U σ) x Finset.univ -
       mixed [o] (sector none U σ) x Finset.univ| ≤ b / (1+r-‖x o.1-z‖)^4

def Regular (η L : ℝ) (U : Correction) :=
  (∀ p, U p ∅ = 0) ∧
  (∀ X : Cloud, separated none η X → ∀ f : Plane ≃ᵢ Plane,
    U none (X.image fun a => (f a.1,a.2)) = U none X) ∧
  ∀ p : Option Period, (∀ a, p = some a → L ≤ a.L) →
    ∀ k (x : Fin k → Plane) (σ : Fin k → Bits),
    (∀ i j, i ≠ j → η < sepDist p (x i) (x j)) →
    ContDiffAt ℝ (if p.isSome then 7 else 6)
      (fun y => sector p U σ y Finset.univ) x

def small (η L b : ℝ) (U : Correction) :=
  Regular η L U ∧ volBound η L U b ∧
    ∀ r : ℕ, 1 ≤ r → r ≤ 7 → opBound η L U r b (decide (r ≤ 6))

def stepFn (t : ℝ) := if 0 < t then Real.exp (-1/t) else 0
def step01 (t : ℝ) := stepFn t / (stepFn t + stepFn (1-t))

def hardFactor (η : ℝ) (p : Period) (X : Cloud) :=
  Real.sqrt (∏ a ∈ X, ∏ b ∈ X.erase a, step01 ((sepDist (some p) a.1 b.1 - η)/η))

def thinned (w : Window) (β μ η : ℝ) (p : Period) (U : Correction) : Measure Config :=
  (LJ.Exp.mQ p.domain).withDensity (fun S => ENNReal.ofReal
    (p.weight w.m w.n β μ S * Real.exp (U (some p) (plain S p)) * hardFactor η p (plain S p)))

/-- Lemma 2.1. Unnormalized coupling, so equality of partition functions is
part of the statement. The initial correction ignores all bits. -/
def ThinAt (w : Window) (β μ η L C c : ℝ) (U : Correction) : Prop :=
  small η L (C * Real.exp (-c*β)) U ∧
  (∀ p X, U p X = U p (X.image fun a => (a.1,∅))) ∧
  ∀ p : Period, L ≤ p.L → ∃ J : Measure (Config × Config),
    J.map Prod.fst = p.raw w.m w.n β μ ∧ J.map Prod.snd = thinned w β μ η p U ∧
    (∀ᵐ z ∂J, z.2.val ⊆ z.1.val) ∧
    (∫⁻ z, z.1.meas p.domain - z.2.meas p.domain ∂J) ≤
      ENNReal.ofReal (C*p.area*Real.exp (-c*β)) * J univ

def Thinning : Prop :=
  ∀ w : Window, ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 < η → η ≤ η₀ →
    ∃ L C c β₀ : ℝ, 0 < L ∧ 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
      ∀ β, β₀ ≤ β → ∀ μ ∈ Icc w.lo w.hi, ∃ U, ThinAt w β μ η L C c U

end Orient
