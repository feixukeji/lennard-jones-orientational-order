import Orient.Blocks
import Orient.Design.Geometry
import Orient.Design.Energy

noncomputable section
open LJ LJ.Local LJ.Exp Set
open scoped Classical
namespace Orient.Concrete

-- (3.2) two tested patches, before adding the spoke ends.
def patch (R : ℕ) (old : Bool) :=
  (box (7*R)).filter fun v =>
    if old then 3*R ≤ 4*rad v ∧ 4*rad v ≤ 25*R else rad v ≤ 5*R+R/2
-- (3.2) only incidences forced by a tested star.
def extend (V : Finset Lattice) :=
  V ∪ (V ×ˢ Finset.univ).image (fun i => i.1+eu i.2)
-- (3.2) completions with prescribed membership, ordered collar and zero bits.
def completions (a : Params) (j : ℕ) (p : Period) (ν : Channel) (A : Cloud) (o : Bool) :=
  let V := patch (a.R j) o
  let I := extend V
  let C := ν.2.1
  let Ω := polygon a j p ν
  {X : Patch | separated p a.η (C ∪ A) ∧ Disjoint C A ∧ ν.2.2 ∈ labels a j C ∧
    (∀ x ∈ A, x.1 ∈ Ω) ∧ (∀ x ∈ C, x.1 ∈ p.domain ∧ x.1 ∉ Ω) ∧
    (∀ v ∈ band a j, X v = liftAt p ν.1 (ν.2.2 v)) ∧
    (∀ v ∈ I, ∃ x ∈ C ∪ A, liftAt p ν.1 x.1 = X v ∧
      (x ∈ A ↔ rad v < 5*a.R j) ∧ (v ∈ V → ∀ k ∈ x.2, a.topBit j < k)) ∧
    (o = false → ∀ x ∈ A, ∃ v ∈ V, X v = liftAt p ν.1 x.1) ∧
    (∀ v ∉ I, X v = 0) ∧ InjOn X ↑I ∧ embedded V X (support p (C ∪ A)) ∧
    0 < ∑ v ∈ boundary (5*a.R j), Local.cross (X v) (X (next v))}
-- (3.2) old tests 2–3: displacement, edge, margin, and strip averages.
def regularity (a : Params) (j : ℕ) (X T : Patch) :=
  let R := a.R j
  let d := X - T
  let V := patch R true
  (∏ v ∈ extend V, cap (a.C₁*a.lam*(R:ℝ)^(1/8:ℝ)) ‖d v‖) *
  (∏ vi ∈ faces V,
    let v := vi.1
    let w := v+eu vi.2
    let u := v+eu (vi.2+1)
    if ∃ y ∈ ({v,w,u} : Finset Lattice), 9*R ≤ 10*rad y ∧ 10*rad y ≤ 61*R then
      cap (a.c₁*a.τ) ‖d v-d w‖ else 1) *
  (∏ v ∈ V.filter (fun v => 2*R ≤ rad v ∧ 4*rad v ≤ 23*R),
    ∏ k ∈ Finset.range (a.topBit j+1), ((lengths X v k).map fun z =>
      rise 1 2 ((R:ℝ)*(1-Real.sqrt (2^k)*z/a.b))).prod) *
  (∏ k ∈ Finset.Icc 1 (12*Nat.clog 2 R), ((rectangles a R k).map fun D =>
    cap (a.C₁*a.lam*((R:ℝ)/mesh a R k)^(1/8:ℝ)) ‖mean D d‖).prod)
-- (3.2) old tests 2 and 4: fit support and a trigger near t_c.
def detect (a : Params) (j : ℕ) (l : ℝ) (p : Period) (ν : Channel) (Y : Cloud) :=
  let R := a.R j
  let t := centre R p ν
  let Q := rotP (angle R p ν)
  cap (l/100) (frob (matrix R p ν - (Q !₂[l,0],Q !₂[0,l]))) *
    cap (a.cz*R) ‖ν.1-t‖ * (1 - ∏ x ∈ Y,
      (1-cap (a.cz*R) ‖liftAt p ν.1 x.1-t‖ * trigger a l j (support p Y) x))
-- (3.2) sum over completions. Both selections include the retained position cutoff.
def weight (a : Params) (l : ℕ → ℝ) (j : ℕ) (p : Period) (ν : Channel) (A : Cloud) (o : Bool) :=
  let R := a.R j
  let Y := ν.2.1 ∪ A
  let V := patch R o
  let lo := if o then a.τ/2 else a.τ/10
  let hi := if o then a.τ else a.τ/8
  max 0 (∑' X : completions a j p ν A o,
    (∏ v ∈ V.filter (· ∈ band a j), cap (K₀ a*R) ‖X.val v-ν.1‖) *
    (∏ v ∈ V, star (support p Y) (l j) lo hi 1.3 (X.val v) (fun i => X.val (v+eu i))) *
    if o then regularity a j X.val (motion R (l j) p ν) * detect a j (l j) p ν Y else 1)
-- (3.2) sum over all interior subsets and all assigned labels.
def total (a : Params) (l : ℕ → ℝ) (j : ℕ) (p : Period) (z : Plane) (X : Cloud) :=
  ∑ A ∈ X.powerset, ∑' f : labels a j (X \ A), weight a l j p (z,X \ A,f) A true
-- (3.2) ignore later colours even on extended sectors.
def prelim (a : Params) (l : ℕ → ℝ) (j : ℕ) (p : Period) (z : Plane) (X : Cloud) :=
  total a l j p z (keepBits (a.topBit j) X)
-- (6.2) normalized old selection u.
def old (a : Params) (l : ℕ → ℝ) (j : ℕ) (p : Period) (ν : Channel) (A : Cloud) :=
  weight a l j p ν A true / (1+prelim a l j p ν.1 (ν.2.1 ∪ A))
-- (6.2) refill v.
def refill (a : Params) (l : ℕ → ℝ) (j : ℕ) (p : Period) (ν : Channel) (A : Cloud) :=
  weight a l j p ν A false
-- (6.1) smooth radial retention about z, before dilating the selected lifts.
def localH (a : Params) (U : ℕ → Correction) (j : ℕ) (p : Period) (ν : Channel) (A : Cloud) :=
  let up := fun X : Cloud => X.image fun x => (liftAt p ν.1 x.1,x.2)
  average (up ν.2.1) (fun x => cap (3*K₀ a*a.R j) ‖x.1-ν.1‖) fun C =>
    convolve a (U j) (a.R j) ν.1 C (up A)

end Orient.Concrete
