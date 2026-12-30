import Orient.Design.Charts

noncomputable section
open LJ LJ.Local LJ.Exp Set
open scoped Classical
namespace Orient.Concrete

-- Before (3.1): unique local lift near z in a half-open centred period.
def liftAt (p : Period) (z x : Plane) :=
  let d := (rotP p.angle).symm (x-z)
  x - p.shift (⌊(d 0 - d 1 / Real.sqrt 3)/p.L + 1/2⌋, ⌊2*d 1/Real.sqrt 3/p.L + 1/2⌋)
-- Before (3.1): retained labels.
def band (a : Params) (j : ℕ) :=
  {v : Lattice | 5*a.R j ≤ rad v ∧ rad v ≤ 5*a.R j + a.R j / 2}
-- Before (3.1): channel assignments padded by zero.
def labels (a : Params) (j : ℕ) (C : Cloud) :=
  {f : Patch | InjOn f (band a j) ∧ (∀ i ∈ band a j, ∃ x ∈ C, f i = x.1) ∧
    ∀ i ∉ band a j, f i = 0}
-- Before (3.1): Iν.
def retained (a : Params) (j : ℕ) (_ : Period) (ν : Channel) :=
  ν.2.1.filter fun x => ∃ v ∈ band a j, rad v ≤ 5*a.R j+a.R j/4 ∧ ν.2.2 v = x.1
-- Before (3.1): K₀ position support.
def K₀ (a : Params) := 30 * (1+Gen.spacing a.w.m a.w.n)
-- (3.1) vertex mean.
def mean (D : Finset Lattice) (X : Patch) := (D.card : ℝ)⁻¹ • ∑ v ∈ D, X v
-- (3.1) four fitting blocks.
def block (R : ℕ) (p : Period) (ν : Channel) (v : Lattice) :=
  mean (box (R/16)) fun u => liftAt p ν.1 (ν.2.2 (u + (21*R/4 : ℕ) • v))
-- (3.1) t_c.
def centre (R : ℕ) (p : Period) (ν : Channel) :=
  let f := block R p ν
  (4:ℝ)⁻¹ • (f (1,0)+f (-1,0)+f (0,1)+f (0,-1))
-- (3.1) unconstrained two-column matrix.
def matrix (R : ℕ) (p : Period) (ν : Channel) :=
  let f := block R p ν
  (2*((21*R/4 : ℕ):ℝ))⁻¹ • columns (f (1,0)-f (-1,0)) (f (0,1)-f (0,-1))
-- (3.1) angle of the proper polar factor.
def angle (R : ℕ) (p : Period) (ν : Channel) :=
  let F := matrix R p ν
  Complex.arg ⟨F.1 0+F.2 1,F.1 1-F.2 0⟩
-- (3.1) T.
def motion (R : ℕ) (l : ℝ) (p : Period) (ν : Channel) (v : Lattice) :=
  centre R p ν + rotP (angle R p ν) (triPoint l v)

-- Before (3.1): counterclockwise boundary step.
def next (v : Lattice) : Lattice :=
  let n := (rad v : ℤ)
  if v.2 = -n ∧ v.1 < n then v+(1,0) else if v.1 = n ∧ v.2 < n then v+(0,1)
  else if v.2 = n ∧ -n < v.1 then v-(1,0) else v-(0,1)
-- Before (3.1): vertices of one square contour.
def boundary (n : ℕ) := (box n).filter (fun v => rad v = n)
-- Before (3.1): open interior by winding number (a boundary point is never inside).
def inside (n : ℕ) (X : Patch) (x : Plane) :=
  (∀ v ∈ boundary n, x ∉ segment ℝ (X v) (X (next v))) ∧
  Real.pi < ∑ v ∈ boundary n,
    let a := X v - x
    let b := X (next v) - x
    Complex.arg ⟨a 0*b 0+a 1*b 1,Local.cross a b⟩
-- Before (3.1): polygon in central representatives.
def polygon (a : Params) (j : ℕ) (p : Period) (ν : Channel) :=
  {x ∈ p.domain | inside (5*a.R j) (liftAt p ν.1 ∘ ν.2.2) (liftAt p ν.1 x)}
-- (3.2) test 1: triangular mesh, including only faces with three tested vertices.
def faces (V : Finset Lattice) :=
  (V ×ˢ Finset.univ).filter fun (v,i) => v+eu i ∈ V ∧ v+eu (i+1) ∈ V
-- (3.2) test 1: embedded faces with no extra particles.
def embedded (V : Finset Lattice) (X : Patch) (S : Set Plane) :=
  let tri := fun vi : Lattice × Fin 6 => ({X vi.1,X (vi.1+eu vi.2),X (vi.1+eu (vi.2+1))} : Set Plane)
  ∀ i ∈ faces V,
    S ∩ convexHull ℝ (tri i) ⊆ tri i ∧
    ∀ h ∈ faces V, convexHull ℝ (tri i) ∩ convexHull ℝ (tri h) ⊆
      convexHull ℝ (tri i ∩ tri h)

-- After (3.1): w_l.
def width (R k : ℕ) := R / (20*(1+k)^2)
-- After (3.1): rectangle size h_l.
def mesh (a : Params) (R k : ℕ) := width R k / (a.Nstar*(1+k)^2)
-- After (3.1): starting and ending radii (half open) of S_l^±.
def strip (R k : ℕ) (outer : Bool) :=
  let d := 3 * ∑ i ∈ Finset.Ico 1 k, width R i
  let w := width R k
  let u := if outer then 4*R+d+w else 3*R-d-2*w
  (u,u+w)
-- After (3.1): split an integer interval into h-blocks; merge the final remainder.
def pieces (h : ℕ) (lo hi : ℤ) :=
  let m := max 1 ((hi-lo).toNat / h)
  (Finset.range m).toList.map fun i =>
    Finset.Ico (lo+i*h) (if i+1=m then hi else lo+(i+1)*h)
-- After (3.1): top/bottom own corners; repeat after interchanging the axes.
def rectangles (a : Params) (R k : ℕ) : List (Finset Lattice) :=
  let cut := pieces (mesh a R k)
  [true,false].flatMap fun side =>
    let d := strip R k side
    let u := (d.1 : ℤ)
    let v := (d.2 : ℤ)
    [false,true].flatMap fun short =>
      let r := if short then u else v
      (cut (1-r) r).flatMap fun I => (cut u v).flatMap fun J =>
        [false,true].flatMap fun neg =>
          let H := if neg then J.image Neg.neg else J
          let D := if short then H ×ˢ I else I ×ˢ H
          [D,D.image Prod.swap]

end Orient.Concrete
