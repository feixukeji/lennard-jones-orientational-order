import Orient.Design.Evolution
import Mathlib.Logic.Equiv.Finset

/-! §4. Store the decoded candidate identifications. Use enumerative coding
on the resulting discrete data, so a spanning tree or dual tree used to bound
the size of the alphabet need not be canonical. -/
noncomputable section
open LJ LJ.Local LJ.Exp Set MeasureTheory
open scoped Classical
namespace Orient.Concrete.Code

-- (4.2) deterministic tie breaking in one cell.
def key (x : Plane) := toLex (x 0,x 1)
-- (4.2) additional tests beyond the installed bits.
def extra (r : Run) (j : ℕ) (p : Period) (X : Cloud) (k : ℕ) (x : Plane) :=
  let S := support p X
  let s := 2^k
  let l := r.spacing j
  let Y := chart S l r.a.τ x s
  0 < factor S l r.a.τ s Y ∧ (∀ v ∈ ball (4*s), Good l (r.a.tol j) S (Y v)) ∧
    ∃ t ∈ lengths Y 0 k, r.a.b < Real.sqrt (2^k)*t
-- (4.2) one root per nonempty marked cell at each scale.
def selections (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  (Finset.range (Nat.log 2 (r.a.M j)+1)).biUnion fun k =>
    let idx := Record.cellIndex p (r.a.M j / 2^k)
    let A := X.filter fun x => if k ≤ r.a.topBit j then k ∈ x.2 else
      100*2^k ≤ r.a.M j ∧ extra r j p X k x.1
    (A.filter fun x => ∀ y ∈ A, idx x.1 = idx y.1 → key x.1 ≤ key y.1).image fun x => (x.1,k)
-- (4.2) failed stars D₀.
def failures (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  (X.filter fun x => ¬ Good (r.spacing j) (r.a.tol j) (support p X) x.1).image Prod.fst
-- (4.2) fixed set K, including the full buffer.
def fixed (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  (selections r j p X).image Prod.fst ∪
  ((X.image Prod.fst).filter fun x => ∃ y ∈ failures r j p X,
    sepDist p x y ≤ (3*r.a.buffer+20)*r.spacing j)

-- (4.5) cell depth and two indices.
abbrev Cell := ℕ × ℕ × ℕ
-- (4.5) dyadic centres.
def ctr (p : Period) (Q : Cell) :=
  ((Q.2.1+1/2:ℝ)/2^Q.1) • p.shift (1,0) + ((Q.2.2+1/2:ℝ)/2^Q.1) • p.shift (0,1)
-- (4.5) side u in lattice units.
def side (M : ℕ) (Q : Cell) := (M:ℝ)/2^Q.1
-- (4.5) period-coordinate maximum norm.
def gauge (p : Period) (v : Plane) :=
  let x := (rotP p.angle).symm v
  max |x 0-x 1/Real.sqrt 3| |2*x 1/Real.sqrt 3|
-- (4.5) u_*.
def threshold (a : Params) := 10000*(1+a.deepFactor)
-- (4.5) stop at a regular or small cell.
def stop (a : Params) (M : ℕ) (p : Period) (K : Finset Plane) (Q : Cell) :=
  side M Q < threshold a ∨ ∀ x ∈ K,
    32*p.L/2^Q.1 < gauge p (liftAt p (ctr p Q) x - ctr p Q)
-- (4.5) first stopping cells in the second tree.
def leaves (a : Params) (M : ℕ) (p : Period) (K : Finset Plane) :=
  ((Finset.range (Nat.clog 2 M+1)).biUnion fun i =>
    ((Finset.range (2^i)) ×ˢ (Finset.range (2^i))).image fun d => (i,d)).filter fun Q =>
      stop a M p K Q ∧ ∀ i < Q.1, ¬stop a M p K (i,Q.2.1/2^(Q.1-i),Q.2.2/2^(Q.1-i))
-- (4.5) chart and small grid precision.
def prec (a : Params) := a.η*a.ε/(10000*threshold a)
-- (4.5) round in physical axes.
def round (h : ℝ) (x : Plane) : Lattice := (⌊x 0/h⌋,⌊x 1/h⌋)
-- (4.5) rounded inverse rigid prediction relative to the cell centre.
def predict (a : Params) (u : ℝ) (d : Lattice × ℤ) (x : Plane) :=
  (prec a*u) • !₂[(d.1.1:ℝ),(d.1.2:ℝ)] + rotP (d.2*prec a) x
-- (4.5) cell enlarged to include all candidate indices.
def localSet (p : Period) (Q : Cell) (S : Set Plane) :=
  {x ∈ S | gauge p (x-ctr p Q) ≤ 3*p.L/2^Q.1}

end Orient.Concrete.Code
