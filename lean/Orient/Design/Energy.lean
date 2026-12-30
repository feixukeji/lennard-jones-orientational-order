import Orient.Design.Charts

noncomputable section
open LJ LJ.Local LJ.Exp MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Concrete

-- (A.1), (6.1) expectation with independent retention.
def average {ι : Type} (I : Finset ι) (p : ι → ℝ) (f : Finset ι → ℝ) :=
  ∑ A ∈ I.powerset, (∏ i ∈ I, if i ∈ A then p i else 1-p i) * f A

-- (A.1) conditional insertion, integrated over the root rank.
def insertion (U : Correction) (V : Finset Lattice) (t : ℝ) (z : Patch) :=
  ∫ p in Icc (0:ℝ) 1, average V (fun i => p * fall (t/2) t ‖z i‖) fun A =>
    let S : Cloud := A.image fun i => (z i,∅)
    U none (insert (0,∅) S) - U none S
-- (A.1) φ_t, with the unpaired bottom scale.
def phi (U : Correction) (V : Finset Lattice) (k : ℕ) (z : Patch) :=
  insertion U V (2^k) z - if k = 0 then 0 else insertion U V (2^k/2) z
-- (A.1) full symmetry orbit cut at Euclidean length r.
def offsets (r : ℝ) := ((box ⌈2*r⌉₊).erase 0).filter fun v => ‖triPoint 1 v‖ ≤ r
-- (A.1) a common correction list radius, independent of the variable spacing.
def listRadius (a : Params) := 10 + 10 / ell a.w.m a.w.n a.thi
-- (B.10) u_*(ℓ), defined following (A.1).
def site (a : Params) (U : Correction) (l : ℝ) :=
  ∑' k : ℕ, phi U (offsets (listRadius a * 2^k)) k (triPoint l)
-- (A.2) Taylor remainder with quadratic continuation.
def pair (a : Params) (z q : Plane) :=
  let V := fun t : ℝ => Gen.V a.w.m a.w.n ‖z+t • q‖
  let A := deriv (deriv V) 0 / 2
  let h := (Real.sqrt a.β)⁻¹
  A + cap (a.pairTol * Real.sqrt a.β * ‖z‖) ‖q‖ *
    (a.β*(V h - V 0 - h*deriv V 0) - A)
-- (A.3) Γ on all unordered pairs including the root.
def shield (a : Params) (V : Finset Lattice) (z q : Patch) :=
  Real.sqrt (∏ i ∈ insert 0 V, ∏ h ∈ (insert 0 V).erase i,
    cap (a.pairTol * Real.sqrt a.β * ‖z i-z h‖) ‖q i-q h‖)
-- (A.3) complete correction remainder.
def remainder (a : Params) (U : Correction) (l : ℝ) (k : ℕ) (q : Patch) :=
  let z := triPoint l
  let V := offsets (listRadius a * 2^k)
  let f := fun t : ℝ => phi U V k (z + t • q)
  let h := (Real.sqrt a.β)⁻¹
  f 0 + h*deriv f 0 - shield a V z q * f h
-- Before (A.5): periodic evaluation relative to an arbitrary root.
def periodic {M : ℕ} (u : Field M) (i : Fin M × Fin M) (v : Lattice) :=
  if h : 0 < M then
    let atIdx := fun x : ℤ => (⟨(x % M).toNat, by
      exact (Int.toNat_lt_of_ne_zero h.ne').mpr (Int.emod_lt_of_pos _ (by omega))⟩ : Fin M)
    u (atIdx (i.1.val+v.1),atIdx (i.2.val+v.2)) else 0
-- (A.6) complete smooth energy, directed pairs have weight one half.
def smoothEnergy (a : Params) (U : Correction) (l : ℝ) {M : ℕ} (u : Field M) :=
  ∑ i, let q := fun v => periodic u i v - u i
       (∑ v ∈ offsets (M/4 : ℝ), pair a (triPoint l v) (q v))/2 +
       ∑ k ∈ (Finset.range (Nat.log 2 M+1)).filter
         (fun k => 8*listRadius a * 2^k ≤ M), remainder a U l k q
-- (B.1), (4.9) complete scaled energy including every active wall.
def convexEnergy (a : Params) (U : Correction) (top : ℕ) (l : ℝ) (M : ℕ) (u : Field M) :=
  ENNReal.ofReal (smoothEnergy a U l u) +
    ∑ i, ∑ k ∈ Finset.range (top+1), ((scaled a (periodic u i) 0 k).map wall).sum

-- (6.1) J∞+U∞.
def planeH (a : Params) (U : Correction) (X : Cloud) :=
  -a.β/2 * (∑ x ∈ X, ∑ y ∈ X.erase x, Gen.V a.w.m a.w.n ‖x.1-y.1‖) + U none X
-- (6.1) radial kernel before normalization.
def kernel (r : ℝ) (x : Plane) := stepFn (1-‖x‖^2/r^2)
-- (6.1) dilation and independent convolution of the retained variables.
def convolve (a : Params) (U : Correction) (R : ℕ) (z : Plane) (C A : Cloud) :=
  let r := a.η / (8*(R:ℝ)^6)
  let I := C ∪ A
  ∫ u : I → Plane,
    let Y := fun B : Cloud => (Finset.univ.filter fun i : I => i.val ∈ B).image fun i =>
      (z + (1+(1:ℝ)/(R:ℝ)^6) • (i.val.1-z) + u i, i.val.2)
    (∏ i, kernel r (u i) / (∫ x, kernel r x)) * (planeH a U (Y I) - planeH a U (Y C))

end Orient.Concrete
