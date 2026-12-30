import Orient.Stage
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section
open Set LJ LJ.Local LJ.Exp
open scoped Classical
namespace Orient.Concrete
-- (2.6) a placement, padded outside the chart.
abbrev Patch := Lattice → Plane

-- (2.5) first stage carrying a bit.
def birth (a : Params) (k : ℕ) :=
  if h : ∃ j, k ≤ a.topBit j then Nat.find h else 0

-- §2.2 before (2.4): bounding square for H(n).
def box (n : ℕ) := Finset.Icc (-(n:ℤ)) n ×ˢ Finset.Icc (-(n:ℤ)) n
-- §2.2 before (2.4): graph ball H(n).
def ball (n : ℕ) := (box n).filter fun v => hex v ≤ n
-- (2.1) rising step of Lemma 2.1.
def rise (a b x : ℝ) := step01 ((x-a)/(b-a))
-- (2.1) reversed step.
def fall (a b x : ℝ) := step01 ((b-x)/(b-a))
-- §3 before (3.1): default upper bound test.
def cap (a x : ℝ) := fall a (2*a) x

-- (2.6) Cartesian columns from the two triangular basis images.
def columns (x y : Plane) : Plane × Plane := (x,(Real.sqrt 3)⁻¹ • ((2:ℝ) • y - x))
-- (2.6) Frobenius length.
def frob (F : Plane × Plane) := Real.sqrt (‖F.1‖^2 + ‖F.2‖^2)
-- (2.6) mean of the two face gradients in one unit cell.
def cell (X : Patch) (v : Lattice) :=
  let x := X v
  let y := X (v+(1,0))
  let z := X (v+(0,1))
  let w := X (v+(1,1))
  (2:ℝ)⁻¹ • columns (y-x+(w-z)) (z-x+(w-y))
-- (2.6) G_{s,v}.
def grad (X : Patch) (s : ℕ) (v : Lattice) :=
  ((s:ℝ)^2)⁻¹ • ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, cell X (v+((i:ℤ),(j:ℤ)))
-- (2.6) full dihedral orbit, with repetitions.
def turn (k : Fin 6) (b : Bool) (v : Lattice) : Lattice :=
  v.1 • eu k + v.2 • eu (if b then k-1 else k+1)
-- (2.6) child minus parent and successive face differences, indexed before conditioning.
def tests (s : ℕ) : List (Patch → Plane × Plane) :=
  (List.finRange 6).flatMap fun k => [false,true].flatMap fun b =>
    let Y := fun X : Patch => X ∘ turn k b
    ([(0,0),(1,0),(0,1),(1,1)] : List Lattice).map (fun d X =>
      grad (Y X) s 0 - grad (Y X) (2*s) (-(s:ℤ) • d)) ++
    if s = 1 then [fun X =>
      let A := Y X (1,0) - Y X 0
      let B := Y X (0,1) - Y X 0
      let C := Y X (-1,1) - Y X 0
      columns A B - columns (B-C) B] else []
-- (2.8) physical, unscaled contrast lengths at v.
def lengths (X : Patch) (v : Lattice) (k : ℕ) :=
  (tests (2^k)).map fun f => frob (f (fun d => X (v+d)))
-- (6.5) arguments in displacement coordinates.
def scaled (a : Params) (u : Patch) (v : Lattice) (k : ℕ) :=
  (lengths u v k).map fun t => Real.sqrt (2^k) * t / (a.b * Real.sqrt a.β)

-- (2.5)–(2.6) specified star, including the other-particle test on all lifts.
def star (S : Set Plane) (ℓ lo hi gap : ℝ) (x : Plane) (y : Fin 6 → Plane) :=
  (∏ i, fall lo hi (err ℓ (y i-x)) * fall lo hi (err ℓ (y (i+1)-y i)) *
    rise (1/2) (3/4) (Local.cross (y i-x) (y (i+1)-x) / ℓ^2)) *
  ∏' z : S, if z.val = x ∨ z.val ∈ range y then 1 else rise gap 1.34 (‖z.val-x‖/ℓ)

-- (2.5)–(2.6) placements: zero extension outside H(4s+1) avoids infinite multiplicity.
def placements (S : Set Plane) (x : Plane) (s : ℕ) :=
  {X : Patch | X 0 = x ∧ InjOn X ↑(ball (4*s+1)) ∧ MapsTo X ↑(ball (4*s+1)) S ∧
    ∀ v ∉ ball (4*s+1), X v = 0}
-- (2.5)–(2.6) product on H(4s).
def factor (S : Set Plane) (ℓ τ : ℝ) (s : ℕ) (X : Patch) :=
  ∏ v ∈ ball (4*s), star S ℓ τ (2*τ) 1.3 (X v) (fun i => X (v + eu i))
-- (2.8) g; clamping is redundant on the six positive placements.
def gateOn (S : Set Plane) (ℓ τ : ℝ) (x : Plane) (s : ℕ) :=
  min 1 (max 0 ((∑' X : placements S x s, factor S ℓ τ s X.val)/6))
-- (2.6) first spoke in lexicographic order; also used in the discrete record.
def chart (S : Set Plane) (ℓ τ : ℝ) (x : Plane) (s : ℕ) :=
  let first := fun X : Patch => toLex (X (1,0) 0, X (1,0) 1)
  if h : ∃ X ∈ placements S x s, 0 < factor S ℓ τ s X ∧
    ∀ Y ∈ placements S x s, 0 < factor S ℓ τ s Y → first X ≤ first Y
  then h.choose else (0 : Patch)
-- (2.8) no colour enters the lifted positions.
def support (p : Period) (X : Cloud) := (p.lift (points X)).val
-- (2.8) g_{x,s} with frozen spacing.
def gate (a : Params) (l : ℕ → ℝ) (p : Period) (X : Cloud) (x : Plane) (k : ℕ) :=
  gateOn (support p X) (l (birth a k)) a.τ x (2^k)
-- (2.8) list at a root, also defined off the support.
def contrasts (a : Params) (l : ℕ → ℝ) (p : Period) (X : Cloud) (x : Plane) (k : ℕ) :=
  lengths (chart (support p X) (l (birth a k)) a.τ x (2^k)) 0 k

-- §3.2 before (3.2): d_i at a possibly defective star.
def trigger (a : Params) (l : ℝ) (j : ℕ) (S : Set Plane) (x : Plane × Bits) :=
  if ∃ k ∈ x.2, k ≤ a.topBit j then 1 else
  1 - (∑' y : {y : Fin 6 → Plane // Function.Injective y ∧ ∀ i, y i ∈ S ∧ y i ≠ x.1},
    star S l (a.tol j) ((a.tol j+a.tol (j+1))/2) 1.31 x.1 y.val)/6

end Orient.Concrete
