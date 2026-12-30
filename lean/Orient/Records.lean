import Orient.Stage

/-! The interface at §§2.2,4. In a fibre of the record the positions of K
are parameters, never integrated as free coordinates. -/
open MeasureTheory Filter Topology Set LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
noncomputable section
namespace Orient

/-- Interior-disc version of Lemma 2.2, expressed on vertices. Local
uniqueness of continuation is tested on overlaps by the oriented edge.
The annular continuation and holonomy estimates belong to the counting block. -/
def Charts : Prop :=
  ∃ q₀ C : ℝ, 0 < q₀ ∧ 0 < C ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ →
    ∀ (S : Config) z (u : ℝ), 10 ≤ u →
      (∀ x ∈ S.val ∩ Metric.closedBall z (4*u), Good 1 q S.val x) →
      let D := S.val ∩ Metric.closedBall z u
      D.Nonempty → ∃ (v : Plane → Lattice) (b : Plane) (θ : ℝ),
        InjOn v D ∧
        (∀ x ∈ D, ‖triPoint 1 (v x) - (b + rotP θ (x-z))‖ ≤ C*Real.sqrt q*u) ∧
        (∀ i, ‖triPoint 1 i - b‖ ≤ (1-C*Real.sqrt q)*u → i ∈ v '' D) ∧
        (∀ x ∈ D, ∀ y ∈ D, near 1 x y ↔ hex (v y - v x) = 1) ∧
        (∀ x ∈ D, ∀ y ∈ D, ∀ w ∈ D, near 1 x y → near 1 x w → near 1 y w →
          0 < Local.cross (y-x) (w-x) →
          0 < Local.cross (triPoint 1 (v y-v x)) (triPoint 1 (v w-v x)))

def LocalCharts : Prop := Rigidity → DiscFixedPoint → Charts

structure Record where
  word : List Bool
  K : Finset Plane
  fixed : ℕ
  free : ℕ
  pin : Fin fixed → Plane
  lift : Fin free → Plane
  selected : Finset (Plane × ℕ)

namespace Record
variable (b : Record)
abbrev Space := Fin b.free → Plane
def placed (p : Period) (x : b.Space) : Cloud :=
  Finset.univ.image (fun i => (p.wrap (b.pin i),∅)) ∪
    Finset.univ.image (fun i => (p.wrap (x i),∅))
def pos (x : b.Space) := Sum.elim b.pin x
def rel (p : Period) (ε : ℝ) (x y : b.Space) :=
  ∀ i h v, ‖(b.pos y i - b.pos x i) - (b.pos y h - b.pos x h)‖ ≤
    ε * ‖b.pos x i - b.pos x h + p.shift v‖
def W (d : ℕ) : ℝ := d + ∑ a ∈ b.selected, (1+Real.log (2^a.2))
def Wplus (d : ℕ) : ℝ := d + ∑ a ∈ b.selected, Real.sqrt (2^a.2)
def cellIndex (p : Period) (k : ℕ) (x : Plane) : ℤ × ℤ :=
  let y := (rotP p.angle).symm x
  (⌊k * (y 0 - y 1 / Real.sqrt 3) / p.L⌋, ⌊k * (2*y 1 / Real.sqrt 3) / p.L⌋)
def occupied (p : Period) (M : ℕ) :=
  ∑ l ∈ Finset.range (Nat.clog 2 M + 1), (b.K.image (cellIndex p (2^l))).card
def depth (p : Period) (ℓ : ℝ) (y : b.Space) :=
  (b.fixed : ℝ) + ∑ i, ((1+(⨅ x : b.K, sepDist p (y i) x.val) / ℓ)^2)⁻¹
end Record

def failed (p : Period) (ℓ q : ℝ) (X : Cloud) :=
  (X.filter fun x => ¬ Good ℓ q (p.lift (points X)).val x.1).card
def deviation (p : Period) (ℓ q : ℝ) (X : Cloud) :=
  let S := p.lift (points X)
  ∑ x ∈ X, if Good ℓ q S.val x.1 then (sInf {u | Good ℓ u S.val x.1})^2 else 0

/-- Each triangle appears six times with an ordered base vertex and
ordered remaining vertices. In the free share restrict only the base. -/
def covered (p : Period) (ℓ q : ℝ) (X : Cloud) (skip : Finset Plane) :=
  let S := (p.lift (points X)).val
  (∑ x ∈ X, ∑' y : S, ∑' z : S, if x.1 ∉ skip ∧ Good ℓ q S x.1 ∧ Good ℓ q S y ∧
    Good ℓ q S z ∧ near ℓ x.1 y ∧ near ℓ x.1 z ∧ near ℓ y z then
    |Local.cross (y.val-x.1) (z.val-x.1)|/2 else 0) / (6*(Real.sqrt 3/2)*ℓ^2)

structure Book where
  encode : ℝ → ℕ → Period → Cloud → Record
  /-- Index the contrasts consistently across the fibre; different choices
  of the first spoke may permute the list in `Run.args`. -/
  tests : ℕ → Period → (b : Record) → Fin b.free → ℕ → List (b.Space → ℝ)

def Run.admissible (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  r.reference j p ∧ r.bad j p X ∧ 0 < r.W j p X ∧
  (∀ x ∈ X, x.1 ∈ p.domain ∧ ∀ k ∈ x.2, k ≤ r.a.topBit j) ∧ separated p r.a.η X

def Record.withoutLift (b : Record) := { b with lift := 0 }

def Book.piece (B : Book) (r : Run) (γ : ℝ) (j : ℕ) (p : Period) (b : Record) : Set b.Space :=
  {x | ∃ X, r.admissible j p X ∧ B.encode γ j p X = {b with lift := x}}

def OnPiece (B : Book) (r : Run) (γ : ℝ) (j : ℕ) (p : Period) (b : Record)
    (Q : Measure b.Space) :=
  IsProbabilityMeasure Q ∧ Integrable id Q ∧ ∀ᵐ x ∂Q, x ∈ B.piece r γ j p b

def Selections (r : Run) (j : ℕ) (p : Period) (X : Cloud) (b : Record) :=
  (∀ x ∈ X, (¬ Good (r.spacing j) (r.a.tol j) (p.lift (points X)).val x.1) →
    ∀ y ∈ X, sepDist p x.1 y.1 ≤ r.a.buffer * r.spacing j → y.1 ∈ b.K) ∧
  (∀ a ∈ b.selected, a.1 ∈ b.K ∧ (a.2 ≤ r.a.topBit j → ∃ x ∈ X, x.1 = a.1 ∧ a.2 ∈ x.2)) ∧
  (∀ k ≤ r.a.topBit j,
    let idx := Record.cellIndex p (r.a.M j / 2^k)
    ∀ x ∈ X, k ∈ x.2 → ∃! y, (y,k) ∈ b.selected ∧ idx x.1 = idx y)

def deep (r : Run) (j : ℕ) (p : Period) (b : Record) (y : b.Space)
    (i : Fin b.free) (k : ℕ) :=
  k ≤ r.a.topBit j ∧ ∀ x ∈ b.K, r.a.deepFactor*2^k*r.spacing j ≤ sepDist p (y i) x

def Book.walls (B : Book) (r : Run) (j : ℕ) (p : Period) (b : Record) (y : b.Space) :=
  (List.finRange b.free).flatMap fun i =>
    (List.range (r.a.topBit j+1)).flatMap fun k =>
      if deep r j p b y i k then (B.tests j p b i k).map fun f => wall ∘ f else []

/-- The entire deep list, with multiplicities, is paid by the indicated
zero bits in every compatible colour assignment. -/
def DeepWalls (B : Book) (r : Run) (γ : ℝ) (j : ℕ) (p : Period) (b : Record) (y : b.Space) :=
  ∀ i k, deep r j p b y i k → ∀ X, r.admissible j p X → ∀ x : b.Space,
    B.encode γ j p X = {b with lift := x} →
    let v := p.wrap (x i)
    r.gate p X v k = 1 ∧ (∀ a ∈ X, a.1 = v → k ∉ a.2) ∧
    (((B.tests j p b i k).map fun f => f x).Perm (r.args p X v k))

-- §5.3 countable pieces on which the coordinate change is a permutation
-- followed by fixed period translations. No measurable structure on Record
-- or choice of a measure on an unlabelled fibre is needed here.
def Book.measurablePieces (B : Book) (r : Run) (γ : ℝ) (j : ℕ) (p : Period) :=
  ∀ n k m (σ : Fin n → Bits) (w : List Bool) (a : Fin k → Fin n)
    (b : Fin m → Fin n) (v : Fin m → Lattice) (tags : Finset (Fin k × ℕ)),
    MeasurableSet {x : Fin n → Plane |
      let X : Cloud := Finset.univ.image fun i => (x i,σ i)
      let pins := x ∘ a
      let output : Record := { word := w, K := Finset.univ.image pins, fixed := k, free := m
                               pin := pins, lift := fun i => x (b i)+p.shift (v i)
                               selected := tags.image fun t => (pins t.1,t.2) }
      X.card = n ∧ r.admissible j p X ∧ B.encode γ j p X = output}

-- (4.6), Table 1: enlarge the geometric constant at the rate-cost step.
-- Its reciprocal pays for a defect before λ, κ and the late constants C,c.
def Params.geometryBound (a : Params) := a.rateCost

def Encoding (r : Run) (j : ℕ) (B : Book) :=
  ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ p, B.measurablePieces r γ j p ∧
    ∀ X, r.admissible j p X →
    let b := B.encode γ j p X
    let d := failed p (r.spacing j) (r.a.tol j) X
    let cells := b.occupied p (r.a.M j)
    Selections r j p X b ∧
    1 ≤ b.fixed ∧ b.fixed = b.K.card ∧ b.K = Finset.univ.image (fun i => p.wrap (b.pin i)) ∧
    (∀ i, b.pin i ∈ p.domain) ∧
    b.fixed + b.free = X.card ∧ b.placed p b.lift = X.image (fun x => (x.1,∅)) ∧
    (∀ Y, r.admissible j p Y →
      let b' := B.encode γ j p Y
      b.word <+: b'.word → b.word = b'.word ∧
        (∀ i ≤ Nat.clog 2 (r.a.M j), b.K.image (Record.cellIndex p (2^i)) =
          b'.K.image (Record.cellIndex p (2^i))) ∧
        (b.K = b'.K → b.withoutLift = b'.withoutLift)) ∧
    (∀ x ∈ B.piece r γ j p b, b.rel p r.a.ε b.lift x) ∧
    (∀ Q, OnPiece B r γ j p b Q →
      let y := ∫ x, x ∂Q
      let Y := b.placed p y
      let D := deviation p (r.spacing j) r.a.analytic Y
      let n := failed p (r.spacing j) r.a.analytic Y
      separated p r.a.η Y ∧ Y.card = X.card ∧ DeepWalls B r γ j p b y ∧
      (∀ i, ∀ x ∈ Y, sepDist p x.1 (y i) ≤ r.a.buffer * r.spacing j →
        Good (r.spacing j) r.a.analytic (p.lift (points Y)).val x.1) ∧
      b.word.length ≤ r.a.geometryBound*((1+Real.log (1/γ))*(1+cells)+b.W d+D) ∧
      b.fixed ≤ r.a.geometryBound*b.W d ∧ b.W d ≤ r.a.geometryBound*b.Wplus d ∧
      b.Wplus d ≤ r.a.geometryBound*(D+n) ∧
      b.depth p (r.spacing j) y ≤ r.a.geometryBound*(b.fixed+cells))

def StaticBound (r : Run) (j : ℕ) :=
  ∀ p, r.reference j p → ∀ Y, separated p r.a.η Y → (∀ x ∈ Y, x.1 ∈ p.domain) →
    ∀ K : Finset Plane,
    let t := r.tRef j
    let ℓ := r.spacing j
    let τ := r.a.analytic
    let J := covered p ℓ τ Y ∅
    let D := deviation p ℓ τ Y
    r.a.geometryBound⁻¹*(D + failed p ℓ τ Y + (r.a.M j : ℝ)^2-J) ≤
      p.energy r.a.w.m r.a.w.n (points Y) - Exp.muT r.a.w.m r.a.w.n t * Y.card +
        gT r.a.w.m r.a.w.n t * (r.a.M j : ℝ)^2 ∧
    J - covered p ℓ τ Y K ∈ Icc 0 (r.a.geometryBound*K.card)

def Entropy {b : Record} (Q : Measure b.Space) (H : ℝ) :=
  ∃ f : b.Space → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
    Q = volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧
    Integrable (fun x => Real.log (f x)) Q ∧ H = - ∫ x, Real.log (f x) ∂Q

/-- (4.3), for arbitrary further conditioning, including the zero-dimensional
case. If a retained wall has infinite expectation the assertion is automatic. -/
def Comparison (r : Run) (j : ℕ) (B : Book) :=
  ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ p (b : Record) Q H,
    b.lift ∈ B.piece r γ j p b → OnPiece B r γ j p b Q → Entropy (b := b) Q H →
    let y := ∫ x, x ∂Q
    let Y := b.placed p y
    let L := B.walls r j p b y
    let ℓ := r.spacing j
    let D := deviation p ℓ r.a.analytic Y
    let A := covered p ℓ r.a.analytic Y b.K
    ∀ skip : Finset (Fin L.length),
      let cost := ∫⁻ x, ∑ i ∈ skipᶜ, L.get i x ∂Q
      cost ≠ ⊤ →
      H + (∫ x, r.smooth j p (b.placed p x) ∂Q) - cost.toReal ≤
        -r.a.β*p.energy r.a.w.m r.a.w.n (points Y) + b.free*(r.F j ℓ - Real.log r.a.β) +
        ℓ * deriv (r.F j) ℓ / 2 * (A - b.free) +
        r.a.C * (D + b.depth p ℓ y + skip.card) + r.a.logErr j

/-- Appendix B, allowing corrections and cutoffs not on the trajectory.
The norm distance only sees the plane and only orders 1,...,6. -/
def PlaneNorm (η : ℝ) (U : Correction) (δ : ℝ) :=
  ∀ l : ℕ, 1 ≤ l → l ≤ 6 → ∀ k (x : Fin k → Plane) (σ : Fin k → Bits)
    (o : Fin l → Op k), allowed η none x o →
    |mixed (List.ofFn o) (sector none U σ) x Finset.univ| ≤ δ * tree none x o

def ReferenceInput (r : Run) (U : Correction) :=
  (∃ L, 0 < L ∧ small r.a.η L r.a.normBudget U) ∧
  (∀ p X, U p X = U p (X.image fun a => (a.1,∅)))

def branch (r : Run) (U : Correction) (k : ℕ) (ℓ : ℝ) :=
  r.site U ℓ + limUnder atTop fun L : ℕ =>
    let K := r.convexEnergy U k ℓ L
    Real.log (∫ v : Field L, (if K v = ⊤ then 0 else
      Real.exp (-(K v).toReal - (∑ i, ‖v i‖^2) / (2*(L:ℝ)^2)))) / (L:ℝ)^2

-- (4.7) reserve space in the final C for the change of coordinates in (2.11).
def Params.Fbudget (a : Params) := Real.sqrt a.C / (2+Gen.spacing a.w.m a.w.n)

def Stability (r : Run) :=
  let I := ell r.a.w.m r.a.w.n '' Icc r.a.tlo r.a.thi
  ∀ U, ReferenceInput r U → ∀ k : ℕ, ∀ x ∈ I,
    let F := branch r U k
    DifferentiableAt ℝ F x ∧ |F x| + |deriv F x| ≤ r.a.Fbudget ∧
    (∀ y ∈ I, |deriv F x - deriv F y| ≤ r.a.Fbudget * |x-y|) ∧
    ∀ V, ReferenceInput r V → ∀ l : ℕ, ∀ δ, 0 ≤ δ → PlaneNorm r.a.η (U-V) δ →
      let G := branch r V l
      let tail := if k = l then 0 else Real.exp (-r.a.c*r.a.β*2^(min k l + 1))
      |F x-G x| + |deriv F x-deriv G x| ≤ r.a.Fbudget*(δ+tail)

-- (2.11) the bounded C^{0,1} response in chemical potential units.
def Run.response (r : Run) (j : ℕ) (t : ℝ) :=
  let x := ell r.a.w.m r.a.w.n t
  r.F j x - x * deriv (r.F j) x / 2

def FreeEnergy (r : Run) (j : ℕ) :=
  let I := ell r.a.w.m r.a.w.n '' Icc r.a.tlo r.a.thi
  (∀ i ≤ j, ∀ x ∈ I, DifferentiableAt ℝ (r.F i) x ∧ |r.F i x| + |deriv (r.F i) x| ≤
     r.a.Fbudget ∧ ∀ y ∈ I, |deriv (r.F i) x - deriv (r.F i) y| ≤ r.a.Fbudget * |x-y|) ∧
  (∀ i < j, ∀ x ∈ I, |r.F (i+1) x - r.F i x| + |deriv (r.F (i+1)) x - deriv (r.F i) x| ≤
     r.a.Fbudget*(r.a.drift i + Real.exp (-r.a.c*r.a.β*r.a.scale i))) ∧
  (∀ x ∈ I, Tendsto (r.massLog j x) atTop (𝓝 (r.F j x - r.site (r.zeroBit j) x))) ∧
  ENNReal.ofReal (Real.exp (r.pressure j - r.a.logErr j)) ≤ r.ideal j ∧ r.ideal j ≠ ⊤

end Orient
