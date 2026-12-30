import Orient.Correction
import Orient.External

/-! Common vocabulary for the finite-volume argument. A `Run` specifies
functions, not assertions. The hypotheses in Blocks are checked on the same
functions, including the same partition integrals and zero-bit correction. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient

structure Setup where
  η : ℝ
  Linit : ℝ
  Cthin : ℝ
  cthin : ℝ
  tlo : ℝ
  thi : ℝ
  shortRange : ℕ
  buffer : ℕ
  analytic : ℝ
  pairTol : ℝ
  ε : ℝ
  deepFactor : ℝ
  cz : ℝ
  τ : ℝ
  c₁ : ℝ
  b : ℝ
  normBudget : ℝ
  Lstar : ℝ
  Nstar : ℕ
  C₁ : ℝ
  B : ℕ
  c₀ : ℝ
  c₃ : ℝ
  rateCost : ℝ

structure Rates where
  lam : ℝ
  κ : ℝ
  c₂ : ℝ
  c₄ : ℝ
  d : ℝ

structure Params extends Setup, Rates where
  w : Window
  q : ℝ
  β : ℝ
  t : ℝ
  C : ℝ
  c : ℝ
  poly : ℕ

namespace Params
variable (a : Params)
def μ := Exp.muT a.w.m a.w.n a.t
def ℓ := ell a.w.m a.w.n a.t
def R (j : ℕ) : ℕ := ⌈a.β^2⌉₊ * a.B^j
def M (j : ℕ) : ℕ := 100*a.R j
def topBit (j : ℕ) : ℕ := Nat.log 2 ⌊(a.R j : ℝ) ^ (3/4 : ℝ)⌋₊
def scale (j : ℕ) : ℕ := 2^a.topBit j
def tol (j : ℕ) := a.τ/4 + a.τ/8*(1-1/(j+1:ℝ))
def radius (j : ℕ) := a.Lstar * (a.R j : ℝ)
def minL : ℕ → ℝ
  | 0 => a.Linit
  | i+1 => a.radius i
def drift (j : ℕ) := Real.exp (-a.d*a.β*(j+1))
def margin (j : ℕ) := a.C * a.β / (a.R j : ℝ)^2
def polynomial (j : ℕ) := a.C * (1 + a.β + a.R j)^a.poly
def δ (j : ℕ) := a.polynomial j * Real.exp (2*a.margin j + a.rateCost*a.κ*a.β -
  a.c₃*a.β - a.c₄*a.β*(j+1))
def logErr (j : ℕ) := a.C * (1 + Real.log (a.M j) + a.β / (a.M j : ℝ)^2)
-- After (8.4): a summable reserve for the simultaneous bounds.
def budget (j : ℕ) := a.normBudget * (1 - (1/2:ℝ)^(j+1))
end Params

abbrev Lattice := ℤ × ℤ
def rad (v : Lattice) := max v.1.natAbs v.2.natAbs
def hex (v : Lattice) := max (rad v) (v.1+v.2).natAbs
def wall (z : ℝ) : ℝ≥0∞ :=
  if z ≤ 1/2 then 0 else if z < 1 then
    ENNReal.ofReal (Real.exp (-3/(z-1/2)) / (1-z)^8) else ⊤

def wallWeight (z : ℝ) :=
  if wall z = ⊤ then 0 else Real.exp (-(wall z).toReal)

/-- Use counting measure on colour words and unordered Lebesgue measure on
positions. The same functional works for a polygon or a full period. -/
def integrate (k : ℕ) (B : Set Plane) (f : Cloud → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
    ∫⁻ x : Fin n → Plane in univ.pi (fun _ => B),
      ∑ σ : Fin n → Fin k → Bool, f (Finset.univ.image fun i =>
        (x i,(Finset.univ.filter (fun b => σ i b)).image Fin.val))

abbrev Channel := Plane × Cloud × (Lattice → Plane)

/-- Coordinates for (6), before forgetting supplied labels. `physical` is
the moving interior for prescribed boundary conditions and the whole period
for periodic ones. The coloured core and fitted displacement field are kept
separate for the statements about which end a function can depend on. -/
structure Seam where
  oldCore : Bool
  periodic : Bool
  core : Cloud
  physical : Cloud
  field : Lattice → Plane
  supplied : ℕ

structure Rules where
  gate : Period → Cloud → Plane → ℕ → ℝ
  /-- Magnitudes of the unscaled physical contrasts in the chosen chart. -/
  contrasts : Period → Cloud → Plane → ℕ → List ℝ
  prelim : ℕ → Period → Plane → Cloud → ℝ
  polygon : ℕ → Period → Channel → Set Plane
  retained : ℕ → Period → Channel → Cloud
  old : ℕ → Period → Channel → Cloud → ℝ
  refill : ℕ → Period → Channel → Cloud → ℝ
  localH : ℕ → Period → Channel → Cloud → ℝ
  fitAngle : ℕ → Period → Channel → ℝ
  /-- Sum of pin weights over all permitted lifts of the supplied labels. -/
  pinMass : ℕ → Period → Channel → Cloud → ℝ
  refillDegree : ℕ
  /-- Compatible labelled inputs and outputs on the four supports. -/
  seams : ℕ → Period → Channel → Set Seam
  /-- Scaled arguments of the common middle walls. -/
  middle : ℕ → Period → Channel → (Lattice → Plane) → List ℝ

abbrev Field (n : ℕ) := Fin n × Fin n → Plane
def pinSet (R M : ℕ) :=
  (Finset.univ : Finset (Fin M × Fin M)).filter fun i =>
    let v : Lattice := ((i.1.val : ℤ) - ↑(M/2), (i.2.val : ℤ) - ↑(M/2))
    20*R ≤ rad v ∧ rad v < 25*R
def pinEnergy {M : ℕ} (R : ℕ) (u : Field M) :=
  let P := pinSet R M
  ‖(P.card : ℝ)⁻¹ • ∑ i ∈ P, u i‖^2 / 2

structure Run extends Rules where
  a : Params
  U : ℕ → Correction
  tRef : ℕ → ℝ
  /-- Appendix B: plane static correction and complete convex energy
  (including walls), evaluated for the given correction and top bit. -/
  site : Correction → ℝ → ℝ
  convexEnergy : Correction → ℕ → ℝ → (L : ℕ) → Field L → ℝ≥0∞
  flow : ℕ → ℝ → Correction
  size : ℕ → ℕ → ℝ
  vol : ℕ → ℝ
  paths : ℕ → Period → Measure (Config × Config × ℕ × Bool)

namespace Run
variable (r : Run)
def zeroBit (j : ℕ) : Correction :=
  fun p X => r.U j p (X.image fun a => (a.1,∅))
def complete (j : ℕ) (ℓ : ℝ) (L : ℕ) :=
  r.convexEnergy (r.zeroBit j) (r.a.topBit j) ℓ L
def massLog (j : ℕ) (ℓ : ℝ) (L : ℕ) :=
  Real.log (∫ v : Field L, (if r.complete j ℓ L v = ⊤ then 0 else
    Real.exp (-(r.complete j ℓ L v).toReal - (∑ i, ‖v i‖^2) / (2*(L:ℝ)^2)))) / (L:ℝ)^2
def F (j : ℕ) (ℓ : ℝ) :=
  r.site (r.zeroBit j) ℓ + limUnder atTop (r.massLog j ℓ)
def spacing (j : ℕ) := ell r.a.w.m r.a.w.n (r.tRef j)
def ideal (j : ℕ) :=
  let L := r.a.M j
  let K := r.complete j (r.spacing j) L
  let c := (L:ℝ)^2 * (r.a.β*(r.a.μ-eT r.a.w.m r.a.w.n (r.tRef j)) +
    r.site (r.zeroBit j) (r.spacing j) - Real.log r.a.β)
  ∫⁻ v : Field L, if K v = ⊤ then 0 else
    ENNReal.ofReal (Real.exp (c-(K v).toReal-pinEnergy (r.a.R j) v))
def pressure (j : ℕ) := (r.a.M j : ℝ)^2 *
  (r.a.β*(r.a.μ-eT r.a.w.m r.a.w.n (r.tRef j))+r.F j (r.spacing j)-Real.log r.a.β)
def reference (j : ℕ) (p : Period) := p.L = r.a.M j * r.spacing j
def exitRate (i : ℕ) (p : Period) (X : Cloud) :=
  (∫ z in p.domain, r.a.κ*r.a.β*r.prelim i p z X/(1+r.prelim i p z X)) / (r.a.R i : ℝ)^2
def chem (j : ℕ) (p : Period) (X : Cloud) :=
  r.a.β*r.a.μ*X.card - ∑ i ∈ Finset.range j, r.exitRate i p X
def smooth (j : ℕ) (p : Period) (X : Cloud) :=
  -r.a.β * p.energy r.a.w.m r.a.w.n (points X) + r.U j p X
def args (p : Period) (X : Cloud) (x : Plane) (k : ℕ) :=
  (r.contrasts p X x k).map fun z => Real.sqrt (2^k)*z/r.a.b
def survival (p : Period) (X : Cloud) (x : Plane) (k : ℕ) :=
  ((r.args p X x k).map wallWeight).prod
def bit (p : Period) (X : Cloud) (x : Plane × Bits) (k : ℕ) :=
  let t := r.gate p X x.1 k * (1-r.survival p X x.1 k)
  if k ∈ x.2 then t else 1-t
def bits (j : ℕ) (p : Period) (X roots : Cloud) :=
  ∏ x ∈ roots, ∏ k ∈ Finset.range (r.a.topBit j + 1), r.bit p X x k
def W (j : ℕ) (p : Period) (X : Cloud) :=
  Real.exp (r.chem j p X + r.smooth j p X) * hardFactor r.a.η p X * r.bits j p X X
def bad (j : ℕ) (p : Period) (X : Cloud) :=
  ∃ x ∈ X, x.2 ≠ ∅ ∨ ¬ Good (r.spacing j) (r.a.tol j) (p.lift (points X)).val x.1
def Z (j : ℕ) (p : Period) :=
  integrate (r.a.topBit j + 1) p.domain fun X => ENNReal.ofReal (r.W j p X)
def Zbad (j : ℕ) (p : Period) :=
  integrate (r.a.topBit j + 1) p.domain fun X =>
    if r.bad j p X then ENNReal.ofReal (r.W j p X) else 0

def crossFactor (p : Period) (C A : Cloud) :=
  hardFactor r.a.η p A * ∏ x ∈ A, ∏ y ∈ C,
    step01 ((sepDist p x.1 y.1 - r.a.η)/r.a.η)

/-- Unlike W, the exterior factors beyond Iν never enter this definition. -/
def gamma (j : ℕ) (p : Period) (ν : Channel) (A : Cloud) :=
  let C := ν.2.1
  if separated p r.a.η (C ∪ A) ∧ Disjoint C A then
    Real.exp (r.chem j p (C ∪ A) - r.chem j p C) * r.crossFactor p C A *
      r.bits j p (C ∪ A) (A ∪ r.retained j p ν)
  else 0

def integralAt (j : ℕ) (p : Period) (ν : Channel) (u : Cloud → ℝ) :=
  integrate (r.a.topBit j + 1) (r.polygon j p ν) fun A =>
    ENNReal.ofReal (u A * r.gamma j p ν A * Real.exp (r.localH j p ν A))
def Zo (j : ℕ) (p : Period) (ν : Channel) := r.integralAt j p ν (r.old j p ν)
def Zn (j : ℕ) (p : Period) (ν : Channel) := r.integralAt j p ν (r.refill j p ν)
def Zop (j : ℕ) (p : Period) (ν : Channel) := r.integralAt j p ν fun A =>
  if 0 < r.old j p ν A then 1 else 0
def Zip (j : ℕ) (p : Period) (ν : Channel) := r.integralAt j p ν fun A =>
  if r.refill j p ν A = 1 then 1 else 0
def Zot (j : ℕ) (p p' : Period) (ν : Channel) :=
  integrate (r.a.topBit j+1) p'.domain fun X =>
    if r.bad j p' X then ENNReal.ofReal (r.W j p' X * r.pinMass j p ν X) else 0

/-- Stage input, including all earlier increments. -/
def Input (j : ℕ) :=
  (∀ i ≤ j, small r.a.η (r.a.minL i) (r.a.budget i) (r.U i)) ∧
  ∀ i < j, ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
    opBound r.a.η (r.a.radius i) (r.U (i+1) - r.U i) k (r.a.drift i)

def Spaced (j : ℕ) :=
  (∀ i ≤ j, r.tRef i ∈ Icc r.a.tlo r.a.thi ∧
    |r.spacing i - r.a.ℓ| ≤ r.a.C * Real.log r.a.β / r.a.β ∧
    r.a.β*(r.a.μ - Exp.muT r.a.w.m r.a.w.n (r.tRef i)) - Real.log r.a.β +
      r.F i (r.spacing i) - r.spacing i * deriv (r.F i) (r.spacing i)/2 = 0) ∧
  ∀ i < j, |r.spacing i / r.spacing j - 1| ≤ r.a.c * (r.a.tol (i+1)-r.a.tol i) ∧
    r.a.R i * |r.spacing i - r.spacing j| ≤ r.a.lam

def Rare (j : ℕ) :=
  ∀ p, r.reference j p → r.Zbad j p ≤ ENNReal.ofReal (Real.exp
    (r.pressure j - r.a.c₀*r.a.β - r.a.c₂*r.a.β*(j+1)))
def ChannelOK (j : ℕ) (p : Period) (ν : Channel) :=
  ν.1 ∈ p.domain ∧ separated p r.a.η ν.2.1 ∧
    (∀ x ∈ ν.2.1, x.1 ∈ p.domain ∧ ∀ k ∈ x.2, k ≤ r.a.topBit j) ∧
    (∀ i, 5*r.a.R j ≤ rad i → rad i ≤ 5*r.a.R j + r.a.R j / 2 →
      ∃ x ∈ ν.2.1, x.1 = ν.2.2 i)
def Ratio (j : ℕ) :=
  ∀ p : Period, r.a.radius j ≤ p.L → ∀ ν, r.ChannelOK j p ν →
    r.Zo j p ν ≤ ENNReal.ofReal (Real.exp
      (-r.a.c₃*r.a.β - r.a.c₄*r.a.β*(j+1))) * r.Zn j p ν
end Run
end Orient
