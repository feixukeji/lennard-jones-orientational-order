import Orient.Design.Seams

noncomputable section
open LJ LJ.Local LJ.Exp MeasureTheory Set Filter Topology
open scoped Classical ENNReal
namespace Orient.Concrete

-- (2.11) a total choice, including a fallback off the induction domain.
def root (a : Params) (F : ℝ → ℝ) :=
  if h : ∃ t ∈ Icc a.tlo a.thi,
    let x := ell a.w.m a.w.n t
    a.β*(a.μ-Exp.muT a.w.m a.w.n t) - Real.log a.β + F x - x*deriv F x/2 = 0
  then h.choose else a.t

-- (B.10) computed before installing any gates.
def free (a : Params) (U : Correction) (j : ℕ) (x : ℝ) :=
  let V : Correction := fun p Y => U p (Y.image fun y => (y.1,∅))
  site a V x + limUnder atTop fun M : ℕ =>
    let K := convexEnergy a V (a.topBit j) x M
    Real.log (∫ v : Field M, if K v = ⊤ then 0 else
      Real.exp (-(K v).toReal - (∑ i, ‖v i‖^2) / (2*(M:ℝ)^2))) / (M:ℝ)^2

-- (2.9) the part of Run read by the forward operator, with no feedback from paths.
def frame (a : Params) (U : ℕ → Correction) : Run :=
  let t := fun j => root a (free a (U j) j)
  let l := fun j => ell a.w.m a.w.n (t j)
  { a, U, tRef := t, site := site a, convexEnergy := convexEnergy a
    size := fun j _ => a.budget j, vol := a.budget
    gate := gate a l, contrasts := contrasts a l
    prelim := prelim a l, polygon := polygon a, retained := retained a
    old := old a l, refill := refill a l, localH := localH a U
    fitAngle := fun j => angle (a.R j), pinMass := pinMass a l
    refillDegree := 16, middle := middle a
    seams := fun _ _ _ => ∅, flow := fun j _ => U j, paths := 0 }

-- (8.2) bounded finite-volume integral curves, including zero-probability sectors.
def solves (r : Run) (j : ℕ) (V : ℝ → Correction) :=
  V 0 = r.U j ∧
  ∀ p : Period, r.a.radius j ≤ p.L →
    (∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ X, r.sectorOK j p X → |V t p X| ≤ C) ∧
    (∀ t ∈ Icc (0:ℝ) 1, ∀ k (x : Fin k → Plane) (σ : Fin k → Bits),
      (∀ i j, i ≠ j → r.a.η < sepDist p (x i) (x j)) →
      (∀ i, ∀ b ∈ σ i, b ≤ r.a.topBit j) →
      ContDiffAt ℝ 7 (fun y => sector p (V t) σ y Finset.univ) x) ∧
    ∀ t ∈ Icc (0:ℝ) 1, ∀ X, r.sectorOK j p X →
      HasDerivWithinAt (fun u => V u p X)
        ((∫ z in p.domain, (r.incoming j p z t X [] (V t)).toReal)/(r.a.R j : ℝ)^2)
        (Icc 0 1) t
-- After (8.4): exhaustion by equilateral tori.
def exhaustion (n : ℕ) : Period := ⟨n+1,0,by positivity⟩
-- (8.2) t=0 keeps the input on all sectors, t>0 ignores future colours.
def advance (r : Run) (j : ℕ) (t : ℝ) : Correction :=
  let V := if h : ∃ f, solves r j f then h.choose else fun _ => r.U j
  if t = 0 then r.U j else fun p X =>
    let Y := keepBits (r.a.topBit j) X
    match p with
    | some q => if r.a.radius j ≤ q.L then V t q Y else r.U j q Y
    | none => limUnder atTop fun n => V t (exhaustion n) (Run.move (exhaustion n) id Y)
-- After (8.4): history restricted to the stages already reached.
def history (a : Params) (U : Correction) : ℕ → ℕ → Correction
  | 0 => fun _ => U
  | j+1 => let H := history a U j
           Function.update H (j+1) (advance (frame a H) j 1)
-- (2.10) diagonal of the finite histories.
def trajectory (a : Params) (U : Correction) (j : ℕ) := history a U j j

-- (9.1) terminal test with the accumulated charge.
abbrev Test := Cloud → ℕ → ℝ≥0∞
-- (2.8) conditional addition of newly reached colours.
def install (r : Run) (p : Period) (j : ℕ) (f : Test) : Test := fun X c =>
  let k := if j = 0 then 0 else r.a.topBit (j-1)+1
  let I := Finset.Ico k (r.a.topBit j+1)
  ∑ σ : X → I → Bool,
    let Y := Finset.univ.image fun x : X =>
      (x.val.1, x.val.2 ∪ (Finset.univ.filter (fun i => σ x i)).image Subtype.val)
    ENNReal.ofReal (∏ x ∈ Y, ∏ i ∈ I, r.bit p Y x i) * f Y c

-- (8.1) one attempt with a uniform centre, including the holding probability.
def attempt (r : Run) (p : Period) (j : ℕ) (f : Test) : Test := fun X c =>
  (ENNReal.ofReal p.area)⁻¹ * ∫⁻ z in p.domain,
    ENNReal.ofReal (1/(1+r.prelim j p z X))*f X c +
    ∑ A ∈ X.powerset, ∑' g : r.labels j (X \ A),
      let ν : Channel := (z,X \ A,g)
      ENNReal.ofReal (r.old j p ν A * r.cutoff j (r.Zn j p ν)) *
      integrate (r.a.topBit j+1) (r.polygon j p ν) fun D =>
        ENNReal.ofReal (r.refill j p ν D * r.gamma j p ν D * Real.exp (r.localH j p ν D)) *
        f ((X \ A) ∪ D) (c + A.card + D.card)
-- (8.1) uniformization for one unit of time.
def jump (r : Run) (p : Period) (j : ℕ) (f : Test) : Test := fun X c =>
  let rate := r.a.κ*r.a.β*p.area/(r.a.R j:ℝ)^2
  ∑' n : ℕ, ENNReal.ofReal (Real.exp (-rate)*rate^n/n.factorial) * (attempt r p j)^[n] f X c

-- (2.1), (9.1) joint measure from Lemma 2.1, including the deletion cost.
def initial (r : Run) (p : Period) : Measure (Config × Config) :=
  let a := r.a
  let W := p.raw a.w.m a.w.n a.β a.μ
  if h : ∃ J : Measure (Config × Config),
      J.map Prod.fst = W ∧ J.map Prod.snd = thinned a.w a.β a.μ a.η p (r.U 0) ∧
      (∀ᵐ z ∂J, z.2.val ⊆ z.1.val) ∧
      (∫⁻ z, z.1.meas p.domain - z.2.meas p.domain ∂J) ≤
        ENNReal.ofReal (a.Cthin*p.area*Real.exp (-a.cthin*a.β)) * J univ
    then (W univ)⁻¹ • h.choose else 0

-- (9.1) initial lift, terminal lift, charge, bad-event flag.
abbrev Output := Config × Config × ℕ × Bool
-- (9.1) forward paths evaluated backwards on an arbitrary terminal event.
def law (r : Run) (j : ℕ) (p : Period) (B : Set Output) :=
  ∫⁻ z, let f : Test := fun X c =>
          B.indicator (fun _ => (1:ℝ≥0∞)) (p.lift z.1,p.lift (points X),c,decide (r.bad j p X))
        let g := (List.range j).foldr (fun i h => install r p i (jump r p i h)) (install r p j f)
        g (plain z.2 p) ((p.central z.1 \ p.central z.2).ncard) ∂initial r p
-- (9.1) measure specified by its measurable events.
def paths (r : Run) (j : ℕ) (p : Period) : Measure Output :=
  if h : ∃ P : Measure Output, ∀ B, MeasurableSet B → P B = law r j p B then h.choose else 0
-- (2.9), (8.2), (9.1) assembled run. Seams and paths read the underlying density.
def run (a : Params) (U : Correction) : Run :=
  let r := frame a (trajectory a U)
  { r with seams := seams r, paths := paths r, flow := fun j => advance (frame a (history a U j)) j }

end Orient.Concrete
