import Orient.Stage

/-! §§6–8. Positions in a channel are central representatives. The lifts
used in the fit are determined by the centre. Derivatives move the output
labels, never the integration variables. -/
open MeasureTheory Set LJ LJ.Local Filter Topology
open scoped Classical ENNReal
noncomputable section
namespace Orient.Run
variable (r : Run)

def refillCost (j : ℕ) := r.a.C * (1+r.a.β+r.a.R j)^r.refillDegree

def mask (P : ℕ → Prop) (u : Lattice → Plane) : Lattice → Plane :=
  fun v => if P (rad v) then u v else 0

def periodField (M : ℕ) (u : Lattice → Plane) : Field M :=
  fun i => u ((i.1.val : ℤ) - ↑(M/2), (i.2.val : ℤ) - ↑(M/2))

/-- Selection factors removed, pin retained. The Jacobian for the complete
input is included in the constant term. -/
def logWeight (j : ℕ) (p p' : Period) (ν : Channel) (e : Seam) :=
  let x := e.physical
  let jac := e.supplied * Real.log r.a.β
  let v := periodField (r.a.M j) e.field
  let pin := pinEnergy (r.a.R j) v
  if e.periodic then
    if e.oldCore then Real.log (r.W j p' x) - pin - jac
    else (r.a.M j : ℝ)^2 * (r.a.β*(r.a.μ-LJ.Exp.eT r.a.w.m r.a.w.n (r.tRef j)) +
      r.site (r.zeroBit j) (r.spacing j) - Real.log r.a.β) -
      (r.complete j (r.spacing j) (r.a.M j) v).toReal - pin
  else Real.log (r.gamma j p ν x) + r.localH j p ν x - jac

abbrev BandField := Lattice → Plane

/-- Splitweight on the positive supports. G and the middle walls see the
same annulus in all four integrals. The inner term sees no exterior flag;
the outer term sees no core flag. -/
def Split (j : ℕ) (p p' : Period) (ν : Channel) :=
  let R := r.a.R j
  (∀ A : Cloud, (∀ x ∈ A, x.1 ∈ r.polygon j p ν ∧ ∀ k ∈ x.2, k ≤ r.a.topBit j) →
    0 < r.old j p ν A * r.gamma j p ν A →
    ∃ e ∈ r.seams j p ν, e.oldCore = true ∧ e.periodic = false ∧ e.physical = A) ∧
  ∃ (G : BandField → ℝ) (L : Bool → Cloud → BandField → ℝ)
    (B : Bool → BandField → ℝ),
    ∀ e ∈ r.seams j p ν,
      let ann := mask (fun n => R ≤ n ∧ n < 5*R) e.field
      let innerEnd := mask (· < 2*R) e.field
      let outerEnd := mask (fun n => 9*R ≤ 2*n) e.field
      let mid := r.middle j p ν ann
      (e.periodic = false → 0 < r.gamma j p ν e.physical ∧
        (e.oldCore = false → r.refill j p ν e.physical = 1)) ∧
      (e.periodic = true → e.oldCore = true →
        r.bad j p' e.physical ∧ 0 < r.W j p' e.physical) ∧
      (e.periodic = true → e.oldCore = false →
        r.complete j (r.spacing j) (r.a.M j) (periodField (r.a.M j) e.field) ≠ ⊤) ∧
      (∀ z ∈ mid, z ∈ Ico (0:ℝ) 1) ∧
      |(-r.logWeight j p p' ν e) - (G ann + (mid.map (fun z => (wall z).toReal)).sum +
        L e.oldCore e.core innerEnd + B e.periodic outerEnd)| ≤ r.a.margin j

def Four (j : ℕ) :=
  ∀ p : Period, r.a.radius j ≤ p.L → ∀ ν, r.ChannelOK j p ν →
    let C := ν.2.1
    r.Zo j p ν ≠ ⊤ ∧ r.Zn j p ν ≠ ⊤ ∧
    (∀ A, separated p r.a.η (C ∪ A) → Disjoint C A →
      (∀ x ∈ A, x.1 ∈ r.polygon j p ν) → (∃ B, 0 < r.old j p ν B) →
      |r.smooth j p (C ∪ A) - r.smooth j p C - r.localH j p ν A| ≤ r.a.margin j) ∧
    ((∃ A, 0 < r.old j p ν A) →
      ENNReal.ofReal (Real.exp (-r.refillCost j)) ≤ r.Zn j p ν) ∧
    (0 < r.Zo j p ν →
      r.Zo j p ν ≤ r.Zop j p ν ∧ r.Zip j p ν ≤ r.Zn j p ν ∧
      ∀ p' : Period, r.reference j p' → p'.angle = r.fitAngle j p ν →
        r.Split j p p' ν ∧
        (∀ X, separated p' r.a.η X → r.pinMass j p ν X ∈ Icc 0 (r.a.C * (r.a.M j : ℝ)^2)) ∧
        r.Zot j p p' ν ≤ ENNReal.ofReal (r.a.C * (r.a.M j : ℝ)^2)*r.Zbad j p')

def band (j : ℕ) : Set Lattice :=
  {v | 5*r.a.R j ≤ rad v ∧ rad v ≤ 5*r.a.R j + r.a.R j / 2}
def labels (j : ℕ) (C : Cloud) :=
  {f : Lattice → Plane | InjOn f (r.band j) ∧
    (∀ i ∈ r.band j, ∃ a ∈ C, f i = a.1) ∧ ∀ i ∉ r.band j, f i = 0}
def cutoff (j : ℕ) (Z : ℝ≥0∞) :=
  if Z = 0 then 0 else step01 ((Real.log Z.toReal + 2*r.refillCost j) /
    r.refillCost j) / Z.toReal

def move (p : Period) (u : Plane → Plane) (X : Cloud) :=
  X.image fun x => (p.wrap (u x.1),x.2)
def partials : List (Plane × Fin 2) → ((Plane → Plane) → ℝ) → (Plane → Plane) → ℝ
  | [], f => f
  | (x,i)::l, f => fun u =>
      deriv (fun t : ℝ => partials l f (Function.update u x
        (u x + t • EuclideanSpace.single i (1:ℝ)))) 0

def coeff (j : ℕ) (p : Period) (z : Plane) (t : ℝ) (C D : Cloud)
    (f : Lattice → Plane) (A : Cloud) (u : Plane → Plane) :=
  let c := move p u C
  let d := move p u D
  let ν : Channel := (z,c,fun i => if i ∈ r.band j then p.wrap (u (f i)) else 0)
  if ∀ a ∈ A, a.1 ∈ r.polygon j p ν then
    r.a.κ*r.a.β*r.old j p ν A * r.cutoff j (r.Zn j p ν) * r.refill j p ν d *
      r.gamma j p ν A * Real.exp (r.localH j p ν d -
        t*(r.exitRate j p (c ∪ A) - r.exitRate j p (c ∪ d)))
  else 0

/-- The inner sum in the forward equation. For a nonempty derivative
word this is the absolute majorant, with ΔH undifferentiated. -/
def incoming (j : ℕ) (p : Period) (z : Plane) (t : ℝ) (X : Cloud)
    (ops : List (Plane × Fin 2)) (U : Correction) :=
  let H := fun Y => -r.a.β*p.energy r.a.w.m r.a.w.n (points Y) + U p Y
  ∑ D ∈ X.powerset,
    let C := X \ D
    ∑' f : r.labels j C,
      integrate (r.a.topBit j + 1) p.domain fun A =>
        ENNReal.ofReal (|partials ops (r.coeff j p z t C D f A) id| *
          Real.exp (H (C ∪ A) - H X))

def sectorOK (j : ℕ) (p : Period) (X : Cloud) :=
  separated p r.a.η X ∧ ∀ x ∈ X, x.1 ∈ p.domain ∧ ∀ k ∈ x.2, k ≤ r.a.topBit j
def Inflow (j : ℕ) :=
  ∀ p : Period, r.a.radius j ≤ p.L → ∀ z ∈ p.domain, ∀ t ∈ Icc (0:ℝ) 1,
    ∀ X, r.sectorOK j p X → ∀ ops : List (Plane × Fin 2), ops.length ≤ 7 →
      (∀ op ∈ ops, ∃ a ∈ X, a.1 = op.1) →
      r.incoming j p z t X ops (r.U j) ≤ ENNReal.ofReal (r.a.δ j)
def B₀ (j : ℕ) := 1+r.a.C*r.a.β+∑ k ∈ Finset.Icc 1 7, r.size j k
def grow (j k : ℕ) := r.a.C * r.a.δ j * r.B₀ j ^ k * (r.a.R j : ℝ)^(8*k)

-- (8.4) finite-volume Taylor estimate using bounded seventh derivatives on tori.
def TorusTaylor (η L : ℝ) (V : Correction) :=
  ∀ k (x : Fin k → Plane) (σ : Fin k → Bits) (A : Finset (Fin k)),
    (∀ i j, i ≠ j → η < ‖x i - x j‖) →
    ∀ (l : List (Op k)), l.length ≤ 5 → ∀ i d,
    ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝[≠] 0, ∃ T ≥ L, ∀ p : Period, T ≤ p.L →
      let f := fun h : ℝ => mixed l (sector p V σ)
        (Function.update x i (x i + h • EuclideanSpace.single d (1:ℝ))) A
      |(f t - f 0)/t - deriv f 0| ≤ C*|t|

def Propagated (j : ℕ) :=
  let L := r.a.radius j
  let η := r.a.η
  r.flow j 0 = r.U j ∧ r.flow j 1 = r.U (j+1) ∧
  volBound η L (r.U j) (r.vol j) ∧
  (∀ k : ℕ, 1 ≤ k → k ≤ 7 → opBound η L (r.U j) k (r.size j k) false) ∧
  ∀ t ∈ Icc (0:ℝ) 1,
    Regular η L (r.flow j t) ∧
    (∀ p : Period, L ≤ p.L → ∀ X, r.sectorOK j p X →
      (r.flow j t p X - r.U j p X) ∈ Icc 0 (r.a.C*r.a.δ j*p.area/(r.a.R j : ℝ)^2) ∧
      HasDerivWithinAt (fun u => r.flow j u p X)
        ((∫ z in p.domain, (r.incoming j p z t X [] (r.flow j t)).toReal)/(r.a.R j : ℝ)^2)
        (Icc 0 1) t) ∧
    opBound η L (r.flow j t - r.U j) 1 (r.a.C*r.a.δ j*r.B₀ j) false ∧
    (∀ k : ℕ, 2 ≤ k → k ≤ 7 → opBound η L (r.flow j t) k
      (r.size j k + r.grow j k) false) ∧
    (∀ k : ℕ, 2 ≤ k → k ≤ 6 → opBound η L (r.flow j t - r.U j) k (r.grow j k) false) ∧
    volBound η L (r.flow j t) ((1+r.vol j)*Real.exp
      (r.a.C*r.a.δ j*r.B₀ j^2*(r.a.R j : ℝ)^8)-1)

end Orient.Run
