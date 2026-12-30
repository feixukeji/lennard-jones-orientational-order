import Orient.Design.Code
import Mathlib.Logic.Equiv.Finset

noncomputable section
open LJ LJ.Local LJ.Exp Set
open scoped Classical
namespace Orient.Concrete.Code

-- (4.5) order by finest occupied cell to avoid recording a permutation across cells.
def pin (p : Period) (M : ℕ) (K : Finset Plane) (i : Fin K.card) :=
  let S := K.image fun x => toLex (toLex (Record.cellIndex p (2^Nat.clog 2 M) x),key x)
  if h : S.card = K.card then
    let y := ofLex (ofLex (S.orderEmbOfFin h i)).2
    !₂[y.1,y.2]
  else 0
-- (4.5) discrete information about one selected contrast.
def witness (r : Run) (j : ℕ) (p : Period) (X : Cloud) (x : Plane) (k : ℕ) :=
  let s := 2^k
  let S := support p X
  let l := if k ≤ r.a.topBit j then r.spacing (birth r.a k) else r.spacing j
  let Y := chart S l r.a.τ x s
  let b := if k ≤ r.a.topBit j then r.a.b/2 else r.a.b
  let i := (tests s).findIdx fun f => decide (b < Real.sqrt s * frob (f Y))
  let G := ((tests s)[i]?.getD 0) Y
  let D := [G.1 0,G.1 1,G.2 0,G.2 1]
  let d := D.findIdx fun t => decide (frob G ≤ 2*|t|)
  (first p (entries r j p X) (p.wrap (Y (1,0))),i,d,decide (0 < D[d]?.getD 0))
-- (4.5) occupied regular leaves in the second tree.
def occupied (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  (leaves r.a (r.a.M j) p (fixed r j p X)).filter fun Q =>
    threshold r.a ≤ side (r.a.M j) Q ∧ (candidates r j p X Q).Nonempty
-- (4.5) full discrete atlas including identifications across holes.
def signature (r : Run) (γ : ℝ) (j : ℕ) (p : Period) (X : Cloud) :=
  let K := fixed r j p X
  let M := r.a.M j
  let A := entries r j p X
  let tree := (Finset.range (Nat.clog 2 M+1)).image fun i =>
    (i,K.image (Record.cellIndex p (2^i)))
  let marks := Finset.univ.image fun i : Fin K.card =>
    let x := pin p M K i
    (i.val,first p A x,decide (x ∈ failures r j p X),
      ((selections r j p X).filter (·.1 = x)).image fun y => (y.2,witness r j p X x y.2))
  let labels := A.image fun i => (i.1,first p A (p.wrap i.2))
  -- The boundary trace estimate in Fibre.Gradient controls the largest
  -- dyadic squares directly from the predictions. Only the finer mean
  -- for the annular argument needs an additional entry.
  let info := (occupied r j p X).image fun Q =>
    (Q,prediction r j p Q X,bin (γ/side M Q) (fine r j p X Q))
  Encodable.encode (tree,marks,labels,info)
-- Construct the record without the word before enumerating its size class.
def draft (r : Run) (j : ℕ) (p : Period) (X : Cloud) : Record :=
  let K := fixed r j p X
  let A := entries r j p X
  let J := ((X.image Prod.fst) \ K).image (first p A)
  { word := [], K, fixed := K.card, free := J.card, pin := pin p (r.a.M j) K
    lift := fun i => lookup A (J.orderEmbOfFin rfl i), selected := selections r j p X }

-- Each further conditional mean gives an admissible integer budget.
-- The smallest one is a function of the discrete signature alone.
open MeasureTheory in
def budgets (r : Run) (γ : ℝ) (j : ℕ) (p : Period) (m : ℕ) : Set ℕ :=
  {n | ∃ X, r.admissible j p X ∧ signature r γ j p X = m ∧
    let b := draft r j p X
    ∃ Q : Measure b.Space, IsProbabilityMeasure Q ∧ Integrable id Q ∧
      (∀ᵐ z ∂Q, ∃ Z, r.admissible j p Z ∧ signature r γ j p Z = m ∧
        draft r j p Z = {b with lift := z}) ∧
      n = ⌈(1+Real.log (1/γ))*(1+b.occupied p (r.a.M j)) +
        b.W (failed p (r.spacing j) (r.a.tol j) X) +
        deviation p (r.spacing j) r.a.analytic (b.placed p (∫ z, z ∂Q))⌉₊}

def cost (r : Run) (γ : ℝ) (j : ℕ) (p : Period) (X : Cloud) :=
  sInf (budgets r γ j p (signature r γ j p X))
-- (4.5) enumerative prefix: unary size class, then self-delimiting binary rank.
def word (r : Run) (γ : ℝ) (j : ℕ) (p : Period) (X : Cloud) :=
  let n := cost r γ j p X
  let m := signature r γ j p X
  let rank := ((Finset.range m).filter fun k =>
    ∃ Y, r.admissible j p Y ∧ cost r γ j p Y = n ∧ signature r γ j p Y = k).card
  let bits := (Nat.digits 2 rank).map (· == 1)
  List.replicate n true ++ [false] ++ List.replicate bits.length true ++ [false] ++ bits
-- (4.3) record, with no free positions encoded in the word.
def encode (r : Run) (γ : ℝ) (j : ℕ) (p : Period) (X : Cloud) : Record :=
  {draft r j p X with word := word r γ j p X}
-- (4.8) retain the labels and relative periods from a reference realization.
def moved (p : Period) (b : Record) (x : b.Space) (y : Plane) :=
  if h : ∃ i, p.wrap (b.lift i) = p.wrap y then y+(x h.choose-b.lift h.choose) else y
-- (4.8) common affine contrasts followed by the physical normalization.
def book (a : Params) (U : Correction) : Book :=
  let r := run a U
  { encode := encode r
    tests := fun _ p b i k =>
      let X := b.placed p b.lift
      let Y := chart (support p X) (r.spacing (birth a k)) a.τ (p.wrap (b.lift i)) (2^k)
      (Concrete.tests (2^k)).map fun f x =>
        Real.sqrt (2^k) * frob (f (moved p b x ∘ Y)) / a.b }

end Orient.Concrete.Code
