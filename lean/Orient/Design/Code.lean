import Orient.Design.Forest

noncomputable section
open LJ LJ.Local LJ.Exp Set MeasureTheory
open scoped Classical
namespace Orient.Concrete.Code

-- (4.5) candidate predictions inside 1.125 Q, and the small leaf grid.
def candidates (r : Run) (j : ℕ) (p : Period) (X : Cloud) (Q : Cell) :=
  let c := ctr p Q
  let u := side (r.a.M j) Q
  let S := support p X
  let d := prediction r j p Q X
  let v := atlas r j p Q X
  let A := (X.image Prod.fst).image (liftAt p c)
  if u < threshold r.a then
    ((A.filter fun x => Record.cellIndex p (2^Q.1) (p.wrap x) =
      ((Q.2.1:ℤ),(Q.2.2:ℤ))).image fun x => (round (prec r.a) (x-c),x))
  else
    (A.filter fun x => x ∈ localSet p Q S ∧
      let y := triPoint 1 (v x) - predict r.a u d 0
      gauge p ((rotP (d.2*prec r.a)).symm y) ≤ 0.5625*u).image fun x => (v x,x)

-- (4.3) candidate labels and lifts.
def entries (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  (leaves r.a (r.a.M j) p (fixed r j p X)).biUnion fun Q =>
    (candidates r j p X Q).image fun i => (Encodable.encode (Q,i.1),i.2)
-- (4.3) remove duplicate candidates modulo periods.
def first (p : Period) (A : Finset (ℕ × Plane)) (x : Plane) :=
  let s := A.filter fun i => p.wrap i.2 = x
  if h : s.Nonempty then (s.image Prod.fst).min' (h.image _) else 0
-- (4.3) retrieve a labelled lift.
def lookup (A : Finset (ℕ × Plane)) (i : ℕ) :=
  if h : ∃ x, (i,x) ∈ A then h.choose else 0
-- (4.3) common forward placement in one local chart.
def forward (r : Run) (j : ℕ) (p : Period) (Q : Cell) (X : Cloud) : Patch :=
  let S := support p X
  fun i => if h : ∃ x ∈ localSet p Q S, atlas r j p Q X x = i then h.choose else 0
-- (4.5) quantized gradient.
def bin (h : ℝ) (G : Plane × Plane) := (round h G.1,round h G.2)
-- Use a lattice square at the predicted centre. Its side is a fixed
-- fraction of u. The square stays inside the common candidate window.
def fineSide (u : ℝ) := ⌊u/100⌋₊

def fineOrigin (a : Params) (u : ℝ) (d : Lattice × ℤ) :=
  centreIndex (predict a u d 0)

def fine (r : Run) (j : ℕ) (p : Period) (Y : Cloud) (Q : Cell) :=
  let u := side (r.a.M j) Q
  let d := prediction r j p Q Y
  grad (forward r j p Q Y) (fineSide u) (fineOrigin r.a u d)
end Orient.Concrete.Code
