import LJCheck.Fix

/-!
# Checkers for the numerical certificate

Everything here is computation on balls; the meaning of each quantity is proved in `LJ/Num/`.
Units: cell centres and half widths are integers in units `2^-13` (cell end points `2^-12`).
-/

namespace LJCheck

/-! ## Data -/

/-- Quadrature nodes and weights on `[-1,1]`, integers at scale `2^420`. -/
structure Quad where
  nq : Nat
  X : Array Int
  W : Array Int

/-- Reference coefficients at scale `2^-80`; index `k` is the `k`-th element of `N₀`, index `0`
being unused (the extra coordinates are exact rationals). -/
structure Coef where
  c : Array Int
  d : Array Int

def parseInts (s : String) : Array Int :=
  ((s.splitOn " ").filterMap String.toInt?).toArray

def parseQuad (s : String) : Quad :=
  let a := parseInts s
  let n := (a.getD 0 0).toNat
  ⟨n, a.extract 1 (n + 1), a.extract (n + 1) (2 * n + 1)⟩

def numNodes : Nat := 138
def dimF : Nat := 276

def parseRef (s : String) : Coef × Coef :=
  let a := parseInts s
  (⟨a.extract 0 139, a.extract 139 278⟩, ⟨a.extract 278 417, a.extract 417 556⟩)

def parseInv (s : String) : Array Int × Array Int :=
  let a := parseInts s
  (a.extract 0 (dimF * dimF), a.extract (dimF * dimF) (2 * (dimF * dimF)))

/-! ## Nodes -/

def resNat : Nat → Nat
  | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 7 | 4 => 9 | _ => 12

/-- The `k`-th positive node. -/
def nodeNat (k : Nat) : Nat := 12 * (k / 6) + resNat (k % 6)

/-- `N₀`. -/
def n0Nat (k : Nat) : Nat := if k = 0 then 0 else nodeNat (k - 1)

/-! ## Constants -/

def thetaR : RB := RB.ofFrac 2 5
def BcR : RB := RB.ofFrac 4 3
def kappaR : RB := piR * (RB.inv bR)
def halfR : RB := RB.ofFrac 1 2
def absB (a : RB) : RB := ⟨(a.mid.natAbs : Int), a.rad⟩

def sectorTerm (k s m : Nat) : Int :=
  unit / (((m * m + m * (s - m) + (s - m) * (s - m)) ^ k : Nat) : Int)

/-- `∑_{1 ≤ s ≤ N} ∑_{1 ≤ m ≤ s} (m² + m n + n²)^(-k)`, `n = s - m`. -/
def sectorSum (k N : Nat) : Int :=
  sumInt (fun s => sumInt (fun m => sectorTerm k (s + 1) (m + 1)) (s + 1)) N

def tailUnits (k N : Nat) : Nat :=
  unit.toNat * 4 ^ k / (3 ^ k * (2 * k - 2) * N ^ (2 * k - 2)) + 1

def zetaR (k N : Nat) : RB := ⟨6 * sectorSum k N, 6 * (N * (N + 1) / 2 + tailUnits k N)⟩

/-- `(cos, sin)` of `π k / 6`. -/
def omega (k : Nat) : CB :=
  let b := bR
  let h := halfR
  let o := RB.ofInt 1
  let z := RB.zero
  match k % 12 with
  | 0 => CB.mk2 o z
  | 1 => CB.mk2 b h
  | 2 => CB.mk2 h b
  | 3 => CB.mk2 z o
  | 4 => CB.mk2 (-h) b
  | 5 => CB.mk2 (-b) h
  | 6 => CB.mk2 (-o) z
  | 7 => CB.mk2 (-b) (-h)
  | 8 => CB.mk2 (-h) (-b)
  | 9 => CB.mk2 z (-o)
  | 10 => CB.mk2 h (-b)
  | _ => CB.mk2 b (-h)

def PcC (l : Nat) : CB :=
  let b := bR
  match l with
  | 0 => CB.ofRB (RB.ofInt 5)
  | 1 => CB.mk2 (RB.ofInt (-1)) (b.mulInt 2)
  | 2 => CB.mk2 (RB.ofInt 1) (b.mulInt 2)
  | 3 => CB.ofRB (RB.ofInt (-2))
  | 4 => CB.mk2 (-halfR) b
  | 5 => CB.mk2 (RB.ofInt (-1)) (b.mulInt (-2))
  | 6 => CB.ofRB (RB.ofInt 1)
  | _ => CB.zero

/-- `P_0, 2P_1, …, 2P_6`. -/
def PcP (l : Nat) : CB := if l = 0 then PcC 0 else (PcC l).mulInt 2

def Acoef (j r : Nat) : CB :=
  sumCB (fun i => ((PcC (j + 1 + i)).mul (omega ((j + 1 + i) * r))).mulRB
    (RB.ofFrac ((j + 1 + i : Nat) : Int) 6)) (6 - j)

def Bcoef (j r : Nat) : CB :=
  sumCB (fun i => (PcC (j + 1 + i)).mul (omega ((j + 1 + i) * r))) (6 - j)

/-! ## Spectral points -/

def nPt (q : Quad) : Nat := 6 * q.nq + 7

def nodeX (q : Quad) (i : Nat) : RB := ⟨(q.X.getD i 0) >>> (340 : Nat), 1⟩
def nodeW (q : Quad) (i : Nat) : RB := ⟨(q.W.getD i 0) >>> (340 : Nat), 1⟩

def tPt (q : Quad) (p : Nat) : RB :=
  if p < 6 * q.nq then
    RB.ofFrac ((2 * (p / q.nq) + 1 : Nat) : Int) 12 + (nodeX q (p % q.nq)).divNat 12
  else RB.ofFrac ((p - 6 * q.nq : Nat) : Int) 6

def wPt (q : Quad) (p : Nat) : RB := (nodeW q (p % q.nq)).divNat 12

def den2 (t : RB) : RB := t * t + thetaR * thetaR

def zOf (t : RB) : CB :=
  let w := RB.inv (den2 t)
  CB.mk2 (-(BcR * t * w)) (BcR * thetaR * w - thetaR)

def lamOf (t : RB) : CB :=
  let w := RB.inv (bR * den2 t)
  CB.mk2 (thetaR * w) (t * w)

/-- `e^{iπ f / 8192}` for real `f`. -/
def tBase (t : RB) : CB := cbexp (((CB.ofRB (piR * t)).mulI).divNat 8192)
def zBase (z : CB) : CB := cbexp (((CB.mulRB piR z).mulI).divNat 8192)

structure Ctx where
  nq : Nat
  npt : Nat
  t : Array RB
  w : Array RB
  lam : Array CB
  z : Array CB
  tTab : Array (Array CB)
  zTab : Array (Array CB)
  a6 : RB
  a12 : RB
  kappa : RB
  A : Array CB
  Bc : Array CB
  ph : Array (Array CB)

def mkA6 : RB := zetaR 3 1000 * RB.inv (zetaR 6 100)

/-- Enclosures of the coefficients and of the free data of `LJ.Pot`. -/
class PotB where
  a6 : RB
  a12 : RB
  c1 : RB
  d1 : RB
  c2 : RB
  d2 : RB

/-- The `(12,6)` potential. -/
instance ljPotB : PotB where
  a6 := mkA6
  a12 := mkA6 * mkA6
  c1 := RB.ofFrac 19 10
  d1 := RB.ofInt 8
  c2 := RB.ofInt 4
  d2 := RB.ofFrac (-39) 10

variable [PotB]

/-- `e^{-iπ t n}` for `n = n0Nat k`, `k < 139`, from `b = e^{iπ t/8192}`. -/
def phaseRow (b : CB) : Array CB :=
  let tab := sqTab b 22
  memo 139 (fun k => (powBits tab 22 0 (8192 * n0Nat k)).conj)

def mkCtx (q : Quad) : Ctx :=
  let n := nPt q
  let t := memo n (tPt q)
  let z := memo n (fun p => zOf (aget t p))
  { nq := q.nq
    npt := n
    t := t
    w := memo (6 * q.nq) (wPt q)
    lam := memo n (fun p => lamOf (aget t p))
    z := z
    tTab := memo n (fun p => sqTab (tBase (aget t p)) 22)
    zTab := memo n (fun p => sqTab (zBase (aget z p)) 22)
    a6 := PotB.a6
    a12 := PotB.a12
    kappa := kappaR
    A := memo 72 (fun i => Acoef (i / 12) (i % 12))
    Bc := memo 72 (fun i => Bcoef (i / 12) (i % 12))
    ph := memo (6 * q.nq) (fun p => phaseRow (tBase (aget t p))) }

/-- Validity of the divisions used by the context. -/
def checkCtx (q : Quad) : Bool :=
  decide (q.nq = 180) && (zetaR 6 100).pos && bR.pos &&
  allUpto (fun p => (den2 (tPt q p)).pos && (bR * den2 (tPt q p)).pos) (nPt q)

/-! ## Spectral masses -/

structure ListD where
  C : RB
  c0 : RB
  d0 : RB
  co : Coef

def list1 (co : Coef) : ListD := ⟨RB.ofFrac (-1) 2, PotB.c1, PotB.d1, co⟩
def list2 (co : Coef) : ListD := ⟨RB.ofFrac 1 2, PotB.c2, PotB.d2, co⟩

def coefC (L : ListD) (k : Nat) : RB := if k = 0 then L.c0 else ⟨L.co.c.getD k 0, 0⟩
def coefD (L : ListD) (k : Nat) : RB := if k = 0 then L.d0 else ⟨L.co.d.getD k 0, 0⟩

/-- `u(n,j,t) e^{iπtn}` and `v(n,j,t) e^{iπtn}`. -/
def uCoef (X : Ctx) (p r : Nat) : CB :=
  CB.mulRB ((piR * piR).mulInt (-2))
    (aget X.A (12 * (p / X.nq) + r) - CB.mulRB (aget X.t p) (aget X.Bc (12 * (p / X.nq) + r)))
def vCoef (X : Ctx) (p r : Nat) : CB :=
  (CB.mulRB (piR.mulInt 2) (aget X.Bc (12 * (p / X.nq) + r))).mulI

def dens (X : Ctx) (L : ListD) (p : Nat) : CB :=
  let u := memo 12 (uCoef X p)
  let v := memo 12 (vCoef X p)
  let ph := aget X.ph p
  sumCB (fun k => aget ph k *
    (CB.mulRB (coefC L k) (aget u (n0Nat k % 12)) +
      CB.mulRB (coefD L k) (aget v (n0Nat k % 12)))) 139

def mass (X : Ctx) (L : ListD) (p : Nat) : CB := CB.mulRB (aget X.w p) (dens X L p)

/-- Spectral masses of `H = p_{Lp} + K p_{Lq}`: first the direct points, then the transformed
ones. -/
def muH (X : Ctx) (Lp Lq : ListD) (mp mq : Array CB) (r : Nat) : CB :=
  if r < X.npt then
    if r < 6 * X.nq then aget mp r else CB.mulRB Lp.C (PcP (r - 6 * X.nq))
  else
    let p := r - X.npt
    (if p < 6 * X.nq then aget mq p else CB.mulRB Lq.C (PcP (p - 6 * X.nq))) * aget X.lam p

def freqH (X : Ctx) (r : Nat) : CB :=
  if r < X.npt then CB.ofRB (aget X.t r) else aget X.z (r - X.npt)
def tabH (X : Ctx) (r : Nat) : Array CB :=
  if r < X.npt then aget X.tTab r else aget X.zTab (r - X.npt)

/-! ## Jets of exponential sums -/

/-- `Re ∑_{r<n} μ_r (iπ f_r ρ)^k / k! e^{iπ f_r c}` for `k < K`, `c = cn/8192`, `ρ = rn/8192`. -/
def expJet (mu freq : Nat → CB) (tab : Nat → Array CB) (n cn rn K : Nat) : Array RB :=
  let rho := RB.ofFrac (rn : Int) 8192
  let seqs := memo n (fun r =>
    let g := (CB.mulRB rho (CB.mulRB piR (freq r))).mulI
    iterArr (mu r * powBits (tab r) 22 0 cn) (fun k v => (v * g).divNat (k + 1)) (K - 1))
  memo K (fun k => sumRB (fun r => (aget (aget seqs r) k).reB) n)

/-- Jet of `H` including the quadrature error. -/
def hJet (X : Ctx) (mu : Array CB) (cn rn K : Nat) : Array RB :=
  let a := expJet (aget mu) (freqH X) (tabH X) (2 * X.npt) cn rn K
  memo K (fun k => (aget a k).widen 1)

/-! ## The direct target `T₁` -/

def coefL (X : Ctx) (q : Nat) : RB :=
  let a12 := X.a12
  let a6 := X.a6
  let k := X.kappa
  match q with
  | 6 => a12
  | 5 => a12 * k
  | 4 => (a12 * (k * k)).divNat 2
  | 3 => (a12 * (k * k * k)).divNat 6 - a6.mulInt 2
  | 2 => (a12 * (k * k * k * k)).divNat 24 - (a6 * k).mulInt 2
  | 1 => (a12 * (k * k * k * k * k)).divNat 120 - a6 * (k * k)
  | _ => RB.zero

def rateR (X : Ctx) : RB := X.kappa - piR * thetaR

def powR (x : RB) (n : Nat) : RB := iterFn (RB.ofInt 1) (fun _ v => v * x) n

/-- Scaled Taylor coefficients of `s ↦ s^(-q)` times `a`. -/
def negPowSeq (a x : RB) (q : Nat) : Array RB :=
  iterArr a (fun l w => ((w * x).mulInt ((q + l : Nat) : Int)).divNat (l + 1)) 23

/-- `e0 g^j / j!` for `j < 24`. -/
def expSeq (e0 g : RB) : Array RB := iterArr e0 (fun j v => (v * g).divNat (j + 1)) 23

def t1Jet (X : Ctx) (cn rn K : Nat) : Array RB :=
  let c := RB.ofFrac (cn : Int) 8192
  let cinv := RB.ofFrac 8192 cn
  let ratio := RB.ofFrac (rn : Int) cn
  let rho := RB.ofFrac (rn : Int) 8192
  let E := expSeq (rbexp (-(rateR X * c))) (-(rateR X * rho))
  let w := memo 6 (fun i =>
    negPowSeq (coefL X (i + 1) * powR cinv (i + 1)) (-ratio) (i + 1))
  let L := memo 24 (fun l => sumRB (fun i => aget (aget w i) l) 6)
  memo K (fun k => sumRB (fun j => aget E j * aget L (k - j)) (k + 1))

/-- Bound for the `K`-th scaled Taylor coefficient of `T₁` on the cell. -/
def t1Rem (X : Ctx) (cn rn K : Nat) : RB :=
  let lo := cn - rn
  let c := RB.ofFrac (lo : Int) 8192
  let cinv := RB.ofFrac 8192 lo
  let ratio := RB.ofFrac (rn : Int) lo
  let rho := RB.ofFrac (rn : Int) 8192
  let E := expSeq (rbexp (-(rateR X * c))) (rateR X * rho)
  let w := memo 6 (fun i =>
    negPowSeq (absB (coefL X (i + 1)) * powR cinv (i + 1)) ratio (i + 1))
  let L := memo 24 (fun l => sumRB (fun i => aget (aget w i) l) 6)
  sumRB (fun j => aget E j * aget L (K - j)) (K + 1)

/-! ## The scaled exponential integral `G₁(z) = e^z E₁(z)` -/

def g1Terms (h x : RB) (g0 : RB) (k : Nat) : RB × RB :=
  iterFn (g0, RB.ofInt 1)
    (fun k p => ((x * (p.2 + p.1.mulInt k)).divNat (k + 1), (p.2 * h).divNat (k + 1))) k

def g1Step (z0 z1 g0 : RB) : RB :=
  let h := z0 - z1
  let seq := iterArr (g0, RB.ofInt 1)
    (fun k p => ((h * RB.inv z0 * (p.2 + p.1.mulInt k)).divNat (k + 1),
      (p.2 * h).divNat (k + 1))) 47
  let S := sumRB (fun k => (seq.getD k (RB.zero, RB.zero)).1) 48
  let R := (g1Terms h (h * RB.inv z1) RB.zero 48).1
  (rbexp (-h) * S).widen R.absHi.toNat

/-- March `G₁` down from `z0` (exact) to `z`, with steps at most `min 6 (z0/4)`. -/
def g1March : Nat → RB → RB → RB → Option RB
  | 0, _, _, _ => none
  | f + 1, z0, g0, z =>
    let z1 : RB := ⟨max ((3 * z0.mid) / 4) (z0.mid - 6 * unit), 0⟩
    if z.hi < z1.mid then
      if z0.pos && z1.pos && decide (z1.hi ≤ z0.lo) then g1March f z1 (g1Step z0 z1 g0) z
      else none
    else if z0.pos && z.pos && decide (z.hi ≤ z0.lo) then some (g1Step z0 z g0)
    else none

/-- Starting abscissa: at least `z + 80`, so that the crude bound `0 ≤ G₁ ≤ 1/Z` suffices. -/
def g1Start (z : RB) : Nat := (z.hi / unit).toNat + 81

def g1At (z : RB) : Option RB :=
  let Z := g1Start z
  g1March 200 (RB.ofInt Z) ⟨unit / (2 * Z : Nat), (unit / (2 * Z : Nat)).toNat + 2⟩ z

/-- `G_p` for `p ≥ 1`. -/
def gUp (z g1 : RB) (p : Nat) : RB :=
  iterFn g1 (fun m g => (RB.ofInt 1 - z * g).divNat (m + 1)) (p - 1)

/-- `(κρ)^l / l! · G_{p-l}(z)`; `ratio = κρ / z`. -/
def uSeq (z g1 ratio : RB) (rl : Array RB) (p : Nat) : Array RB :=
  iterArr (gUp z g1 p) (fun l u =>
    if l + 1 < p then aget rl (l + 1) * gUp z g1 (p - (l + 1))
    else (ratio * (aget rl l + u.mulInt ((l + 1 - p : Nat) : Int))).divNat (l + 1)) 23

def cv6 (X : Ctx) : RB :=
  let k := X.kappa
  (X.a12 * (k * k * k * k * k)).divNat 120
def cv3 (X : Ctx) : RB := -(X.a6 * (X.kappa * X.kappa))

def pthR : RB := piR * thetaR

def g2Body (X : Ctx) (cn rn K : Nat) (g1 : RB) : Array RB :=
  let c := RB.ofFrac (cn : Int) 8192
  let z := X.kappa * c
  let rho := RB.ofFrac (rn : Int) 8192
  let ratio := RB.ofFrac (rn : Int) cn
  let rl := expSeq (RB.ofInt 1) (X.kappa * rho)
  let u6 := uSeq z g1 ratio rl 6
  let u3 := uSeq z g1 ratio rl 3
  let V := memo 24 (fun l =>
    let v := X.kappa * (cv6 X * aget u6 l + cv3 X * aget u3 l)
    if l % 2 = 0 then v else -v)
  let E := expSeq (RB.ofInt 1) (pthR * rho)
  let e := rbexp (pthR * c - z)
  memo K (fun k => e * sumRB (fun j => aget E j * aget V (k - j)) (k + 1))

/-- Scaled Taylor coefficients of `e^{πθy} V̂_L(y)`. -/
def g2Jet (X : Ctx) (cn rn K : Nat) : Option (Array RB) :=
  (g1At (X.kappa * RB.ofFrac (cn : Int) 8192)).map (g2Body X cn rn K)

def g2RemBody (X : Ctx) (cn rn K : Nat) (g1 : RB) : RB :=
  let lo := cn - rn
  let z := X.kappa * RB.ofFrac (lo : Int) 8192
  let rho := RB.ofFrac (rn : Int) 8192
  let ratio := RB.ofFrac (rn : Int) lo
  let rl := expSeq (RB.ofInt 1) (X.kappa * rho)
  let u6 := uSeq z g1 ratio rl 6
  let u3 := uSeq z g1 ratio rl 3
  let V := memo 24 (fun l =>
    X.kappa * (absB (cv6 X) * aget u6 l + absB (cv3 X) * aget u3 l))
  let E := expSeq (RB.ofInt 1) (pthR * rho)
  let e := rbexp (pthR * RB.ofFrac ((cn + rn : Nat) : Int) 8192 - z)
  e * sumRB (fun j => aget E j * aget V (K - j)) (K + 1)

def g2Rem (X : Ctx) (cn rn K : Nat) : Option RB :=
  (g1At (X.kappa * RB.ofFrac ((cn - rn : Nat) : Int) 8192)).map (g2RemBody X cn rn K)

/-! ## Errors and remainders of `H` -/

def delta0 : RB := RB.ofFrac 1 10000000
def kenvR : RB := RB.ofFrac 1877 10000
def c1173 : RB := RB.ofFrac 1173 100
def c29 : RB := RB.ofFrac 29 10

/-- Bound for `(H_exact - H_ref)^{(k)} ρ^k / k!`. -/
def hErr (cn rn K : Nat) : Array Int :=
  let c := RB.ofFrac (cn : Int) 8192
  let rho := RB.ofFrac (rn : Int) 8192
  let e := rbexp (-(kenvR * c))
  let a := expSeq (RB.ofInt 1) (piR * rho)
  let b := expSeq (RB.ofInt 1) (c1173 * rho)
  memo K (fun k => (delta0.mulInt 198 * (aget a k + c29 * aget b k * e)).hi)

def normRef (co : Coef) : RB :=
  ⟨sumInt (fun k => ((co.c.getD (k + 1) 0).natAbs : Int) + (co.d.getD (k + 1) 0).natAbs) 138, 0⟩

/-- `∑ (|c_n| + |d_n|) 2^⌈0.756 n⌉`, used for the quadrature error of the jets of `H`. -/
def expNorm (co : Coef) : Int :=
  sumInt (fun k => (((co.c.getD (k + 1) 0).natAbs : Int) + (co.d.getD (k + 1) 0).natAbs) *
    (2 ^ ((756 * nodeNat k + 999) / 1000) : Nat)) 138

def checkNorm (co : Coef) : Bool :=
  decide (expNorm co ≤ 2 ^ 230) && decide ((normRef co).mid ≤ 20 * unit)

def checkRef (r : String) : Bool :=
  let c := parseRef r
  checkNorm c.1 && checkNorm c.2

/-- `25|C| + 198(|c₀| + |d₀| + ‖x‖)`. -/
def bigV (L : ListD) : RB :=
  absB L.C |>.mulInt 25 |>.add
    ((absB L.c0 + absB L.d0 + normRef L.co + delta0).mulInt 198)

def hRem (Vp Vq : RB) (cn rn K : Nat) : Int :=
  let rho := RB.ofFrac (rn : Int) 8192
  let a := expSeq (RB.ofInt 1) (piR * rho)
  let b := expSeq (RB.ofInt 1) (c1173 * rho)
  let e := rbexp (-(kenvR * RB.ofFrac ((cn - rn : Nat) : Int) 8192))
  (Vp * aget a K + Vq * c29 * aget b K * e).hi

/-! ## Cells -/

def lbVal (a : Array RB) (err : Array Int) (B : Int) (K : Nat) : Int :=
  (aget a 0).lo - aget err 0 -
    sumInt (fun k => (aget a (k + 1)).absHi + aget err (k + 1)) (K - 1) - B

def lbSecond (a : Array RB) (err : Array Int) (B : Int) (K : Nat) : Int :=
  2 * ((aget a 2).lo - aget err 2) -
    sumInt (fun i => (((i + 3) * (i + 2) : Nat) : Int) *
      ((aget a (i + 3)).absHi + aget err (i + 3))) (K - 3) -
    ((K * (K - 1) : Nat) : Int) * B

structure Env where
  X : Ctx
  L1 : ListD
  L2 : ListD
  mu1 : Array CB
  mu2 : Array CB
  V1 : RB
  V2 : RB

def mkEnv (q : Quad) (r : Coef × Coef) : Env :=
  let X := mkCtx q
  let L1 := list1 r.1
  let L2 := list2 r.2
  let m1 := memo (6 * X.nq) (mass X L1)
  let m2 := memo (6 * X.nq) (mass X L2)
  { X := X
    L1 := L1
    L2 := L2
    mu1 := memo (2 * X.npt) (muH X L1 L2 m1 m2)
    mu2 := memo (2 * X.npt) (muH X L2 L1 m2 m1)
    V1 := bigV L1
    V2 := bigV L2 }

def KT : Nat := 20

/-- Scaled jet of `F₁ = T₁ - H₁` or `F₂ = H₂ + e^{πθy}V̂_L` for the reference lists. -/
def fJet (E : Env) (side cn rn K : Nat) : Option (Array RB) :=
  if side = 0 then
    let T := t1Jet E.X cn rn K
    let H := hJet E.X E.mu1 cn rn K
    some (memo K (fun k => aget T k - aget H k))
  else
    match g2Jet E.X cn rn K with
    | none => none
    | some G =>
      let H := hJet E.X E.mu2 cn rn K
      some (memo K (fun k => aget H k + aget G k))

def fRem (E : Env) (side cn rn K : Nat) : Option Int :=
  if side = 0 then
    some ((t1Rem E.X cn rn K).hi + hRem E.V1 E.V2 cn rn K)
  else
    match g2Rem E.X cn rn K with
    | none => none
    | some G => some (G.hi + hRem E.V2 E.V1 cn rn K)

def cellOk (cn rn : Nat) : Bool :=
  decide (0 < rn) && decide (rn < cn) && decide (rn ≤ 1024) && decide (cn + rn ≤ 737280)

def valCheck (E : Env) (side cn rn : Nat) : Bool :=
  cellOk cn rn &&
  match fJet E side cn rn KT, fRem E side cn rn KT with
  | some a, some B => decide (0 < lbVal a (hErr cn rn KT) B KT)
  | _, _ => false

def secondCheck (E : Env) (side cn rn : Nat) : Bool :=
  cellOk cn rn &&
  match fJet E side cn rn KT, fRem E side cn rn KT with
  | some a, some B => decide (0 < lbSecond a (hErr cn rn KT) B KT)
  | _, _ => false

/-- `F > 0` on `[lo, hi]` (units `2^-12`), adaptive bisection. -/
def checkReg (E : Env) (side : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, lo, hi =>
    (decide (6 * (hi - lo) ≤ lo + hi) && valCheck E side (lo + hi) (hi - lo)) ||
    (decide (lo + 1 < hi) && checkReg E side f lo ((lo + hi) / 2) &&
      checkReg E side f ((lo + hi) / 2) hi)

/-- Half width (units `2^-13`) of the node cell around `m`; `0` if none works. -/
def nodeRad (E : Env) (side m : Nat) : Nat :=
  if secondCheck E side (8192 * m) 1024 then 1024
  else if secondCheck E side (8192 * m) 512 then 512
  else if secondCheck E side (8192 * m) 256 then 256
  else 0

def checkCover (E : Env) (side : Nat) : Nat → List Nat → Nat → Bool
  | prev, [], stop => checkReg E side 40 prev stop
  | prev, m :: rest, stop =>
    let r := nodeRad E side m
    decide (0 < r) && checkReg E side 40 prev (4096 * m - r / 2) &&
      checkCover E side (4096 * m + r / 2) rest stop

def cellChunk (q : String) (r : String) (side prev : Nat) (nodes : List Nat) (stop : Nat) : Bool :=
  let qd := parseQuad q
  checkCtx qd && checkRef r && checkCover (mkEnv qd (parseRef r)) side prev nodes stop

/-! ## Residual at the nodes -/

def qR (r : Nat) : RB :=
  let p2 := piR * piR
  let b := bR
  match r % 12 with
  | 0 | 4 => p2.divNat 3
  | 1 | 3 => (p2.mulInt 2).divNat 3 * (RB.ofInt 2 - b.mulInt 2)
  | _ => (p2.mulInt 2).divNat 3 * (RB.ofInt 2 + b.mulInt 2)

def dR (r : Nat) : RB :=
  let p := piR
  let b := bR
  match r % 12 with
  | 0 => (p.mulInt (-7) * b).divNat 9
  | 1 => (p * (RB.ofInt 3 + b.mulInt 2)).divNat 18
  | 3 => -((p * (RB.ofInt 3 + b.mulInt 2)).divNat 18)
  | 4 => (p.mulInt 7 * b).divNat 9
  | 7 => -((p * (RB.ofInt 3 - b.mulInt 2)).divNat 18)
  | _ => (p * (RB.ofInt 3 - b.mulInt 2)).divNat 18

def resTerm (E : Env) (side m : Nat) : Int :=
  match fJet E side (8192 * m) 8192 2 with
  | none => unit * unit
  | some a =>
    let iq := RB.inv (qR (m % 12))
    (aget a 0 * iq).absHi + ((aget a 1 - dR (m % 12) * aget a 0) * iq).absHi

def resSum (E : Env) (side : Nat) : Int := sumInt (fun i => resTerm E side (nodeNat i)) 138

def checkRes (q r : String) : Bool :=
  let qd := parseQuad q
  let E := mkEnv qd (parseRef r)
  checkCtx qd && checkRef r && allUpto (fun k => (qR k).pos) 12 &&
  decide (resSum E 0 ≤ unit / 10000000000) && decide (resSum E 1 ≤ unit / 10000000000)

/-! ## Finite block -/

def kvEntry (X : Ctx) (i p : Nat) : CB :=
  let m := nodeNat (i / 2)
  let v := CB.mulRB (aget X.w p) (aget X.lam p * powBits (aget X.zTab p) 22 0 (8192 * m))
  if i % 2 = 0 then v else v * (CB.mulRB piR (aget X.z p)).mulI

def gvEntry (X : Ctx) (k p : Nat) : CB :=
  let n := nodeNat (k / 2)
  aget (aget X.ph p) (k / 2 + 1) * (if k % 2 = 0 then uCoef X p (n % 12) else vCoef X p (n % 12))

/-- Sum of `|re|+|im|` and the largest radius of a row. -/
def rowStat (f : Array CB) (N : Nat) : Nat × Nat :=
  (sumNat (fun p => (aget f p).nrm) N, maxNat (fun p => (aget f p).rad) N)

def dotRe (a b : Array CB) (N : Nat) : Int :=
  sumInt (fun p => (aget a p).re * (aget b p).re - (aget a p).im * (aget b p).im) N

def qErr (m n : Nat) : Nat :=
  let e := 17 + (756 * n + 999) / 1000 + (368 * m + 999) / 1000
  if e + 3 ≤ 280 then 1 else 2 ^ (e + 3 - 280)

/-- Flat `dimF × dimF` table of `K(e_k)^{(i mod 2)}` at the `i/2`-th node. -/
def kTable (X : Ctx) : Array RB :=
  let N := 6 * X.nq
  let kv := memo dimF (fun i => memo N (kvEntry X i))
  let gv := memo dimF (fun k => memo N (gvEntry X k))
  let ks := memo dimF (fun i => rowStat (aget kv i) N)
  let gs := memo dimF (fun k => rowStat (aget gv k) N)
  memo (dimF * dimF) (fun x =>
    let i := x / dimF
    let k := x % dimF
    (⟨shr (dotRe (aget kv i) (aget gv k) N),
      ((aget ks i).1 * (aget gs k).2 + (aget gs k).1 * (aget ks i).2 +
        N * (aget ks i).2 * (aget gs k).2) >>> (80 : Nat) + 2 +
        qErr (nodeNat (i / 2)) (nodeNat (k / 2))⟩ : RB))

/-- Flat table of the finite block `D = -J K`. -/
def dMat (X : Ctx) : Array RB :=
  let K := kTable X
  let iq := memo 12 (fun r => RB.inv (qR r))
  let D := memo 12 dR
  memo (dimF * dimF) (fun x =>
    let i := x / dimF
    let k := x % dimF
    let r := nodeNat (i / 2) % 12
    if i % 2 = 0 then -(aget K (dimF * i + k) * aget iq r)
    else (aget D r * aget K (dimF * (i - 1) + k) - aget K (dimF * i + k)) * aget iq r)

def colAbs (R : Array Int) (k : Nat) : Int :=
  sumInt (fun i => ((R.getD (dimF * i + k) 0).natAbs : Int)) dimF

def checkInv (R : Array Int) (eps : Int) (D : Array RB) : Bool :=
  let M := memo dimF (fun k => memo dimF (fun j =>
    (if k = j then unit else 0) - eps * (aget D (dimF * k + j)).mid))
  let cR := memo dimF (colAbs R)
  allUpto (fun k => decide (aget cR k ≤ 33 * 1073741824)) dimF &&
  allUpto (fun j =>
    decide (sumInt (fun i =>
        (((if i = j then unit * 1073741824 else 0) -
          sumInt (fun k => R.getD (dimF * i + k) 0 * aget (aget M k) j) dimF).natAbs : Int)) dimF +
      sumInt (fun k => aget cR k * ((aget D (dimF * k + j)).rad : Int)) dimF ≤
        unit * 1048576)) dimF

def checkBlock (q inv : String) : Bool :=
  let qd := parseQuad q
  let X := mkCtx qd
  let R := parseInv inv
  let D := dMat X
  checkCtx qd && allUpto (fun k => (qR k).pos) 12 &&
  checkInv R.1 1 D && checkInv R.2 (-1) D

/-! ## Quadrature moments -/

def powSeq420 (x : Int) : Array Int := iterArr (2 ^ 420) (fun _ v => (v * x) >>> (420 : Nat)) 359

def checkQuad (s : String) : Bool :=
  let q := parseQuad s
  let pw := memo q.nq (fun i => powSeq420 (q.X.getD i 0))
  decide (q.nq = 180) &&
  allUpto (fun i => decide ((q.X.getD i 0).natAbs ≤ 2 ^ 420)) q.nq &&
  decide (sumInt (fun i => ((q.W.getD i 0).natAbs : Int)) q.nq ≤ 201 * 2 ^ 420 / 100) &&
  allUpto (fun k =>
    let S := sumInt (fun i => (q.W.getD i 0 * aget (aget pw i) k) >>> (420 : Nat)) q.nq
    decide ((S * (k + 1 : Nat) - (if k % 2 = 0 then 2 * 2 ^ 420 else 0)).natAbs ≤
      2 ^ 29 * (k + 1))) 360

/-! ## Sine product barrier `P(s) ≥ (s-m)²/2` -/

def pJet (X : Ctx) (cn rn K : Nat) : Array RB :=
  expJet PcP (fun l => CB.ofRB (RB.ofFrac (l : Int) 6))
    (fun l => aget X.tTab (6 * X.nq + l)) 7 cn rn K

def gPJet (X : Ctx) (m cn rn : Nat) : Array RB :=
  let P := pJet X cn rn 16
  let u := RB.ofFrac ((cn : Int) - 8192 * m) 8192
  let rho := RB.ofFrac (rn : Int) 8192
  memo 16 (fun k =>
    if k = 0 then aget P 0 - (u * u).divNat 2
    else if k = 1 then aget P 1 - u * rho
    else if k = 2 then aget P 2 - (rho * rho).divNat 2
    else aget P k)

def pRem (rn : Nat) : Int :=
  ((aget (expSeq (RB.ofInt 1) (piR * RB.ofFrac (rn : Int) 8192)) 16).mulInt 25).hi

def pValCheck (X : Ctx) (m cn rn : Nat) : Bool :=
  decide (0 < rn) && decide (rn ≤ 4096) &&
  decide (0 < lbVal (gPJet X m cn rn) #[] (pRem rn) 16)

def pRegCheck (X : Ctx) (m : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, lo, hi =>
    pValCheck X m (lo + hi) (hi - lo) ||
    (decide (lo + 1 < hi) && pRegCheck X m f lo ((lo + hi) / 2) &&
      pRegCheck X m f ((lo + hi) / 2) hi)

def pNodeCheck (X : Ctx) (m : Nat) : Bool :=
  decide (0 < lbSecond (gPJet X m (8192 * m) 512) #[] (pRem 512) 16)

def pPiece (X : Ctx) (m lo hi : Nat) : Bool :=
  pRegCheck X m 30 lo (4096 * m - 256) && pNodeCheck X m && pRegCheck X m 30 (4096 * m + 256) hi

def checkPCore (X : Ctx) : Bool :=
  pPiece X 1 2048 8192 && pPiece X 3 8192 14336 && pPiece X 4 14336 22528 &&
  pPiece X 7 22528 32768 && pPiece X 9 32768 43008 && pPiece X 12 43008 51200

def checkP (q : String) : Bool :=
  let qd := parseQuad q
  checkCtx qd && checkPCore (mkCtx qd)

/-! ## Tail and dual origin -/

def rLow (L : ListD) : RB :=
  halfR - sumRB (fun k =>
    if n0Nat k ≤ 88 then
      absB (coefC L k) * RB.ofFrac 4 ((179 - 2 * n0Nat k) * (179 - 2 * n0Nat k)) +
      absB (coefD L k) * RB.ofFrac 2 (179 - 2 * n0Nat k)
    else RB.zero) 139 - (delta0.mulInt 2).divNat 3

def normHigh (co : Coef) : RB :=
  ⟨sumInt (fun k => if 88 < n0Nat (k + 1) then
      ((co.c.getD (k + 1) 0).natAbs : Int) + (co.d.getD (k + 1) 0).natAbs else 0) 138, 0⟩

def zBound (Lp Lq : ListD) : RB :=
  (normHigh Lp.co + delta0).mulInt 198 * (piR * piR) +
  bigV Lq * c29 * (c1173 * c1173) * rbexp (-(kenvR * RB.ofFrac 179 2)) + RB.ofFrac 1 1000

def checkTailCore (c : Coef × Coef) : Bool :=
  let L1 := list1 c.1
  let L2 := list2 c.2
  decide (unit / 3 < (rLow L1).lo) && decide (unit / 3 < (rLow L2).lo) &&
  decide ((zBound L1 L2).hi < unit / 4) && decide ((zBound L2 L1).hi < unit / 4)

def checkTail (r : String) : Bool := checkTailCore (parseRef r) && checkRef r

/-- Lower bound for `ρ H₂'` on `[0, 1/256]`, `ρ = 1/512`. -/
def originH (E : Env) : Int :=
  let a := hJet E.X E.mu2 16 16 KT
  let err := hErr 16 16 KT
  (aget a 1).lo - aget err 1 -
    sumInt (fun i => ((i + 2 : Nat) : Int) *
      ((aget a (i + 2)).absHi + aget err (i + 2))) (KT - 2) -
    (KT : Int) * hRem E.V2 E.V1 16 16 KT

/-- Lower bound for `V̂' + πθ V̂` on `(0, 1/256]`. -/
def originL (E : Env) (g1 : RB) : RB :=
  let X := E.X
  let z := X.kappa * RB.ofFrac 1 256
  let k := X.kappa
  let E2 := rbexp (-z) * gUp z g1 2
  let E6 := rbexp (-z) * gUp z g1 6
  let Vd := k * k * (X.a6 * (k * k) * E2 - (cv6 X).divNat 4)
  let Vv := k * (cv6 X * E6 - (X.a6 * (k * k)).divNat 2)
  Vd + pthR * Vv

def originCheckCore (E : Env) : Bool :=
  (g1At (E.X.kappa * RB.ofFrac 1 256)).any (fun g1 =>
    decide (0 < (originL E g1).lo) &&
      decide (0 < originH E + (RB.ofFrac 1 512 * originL E g1).lo))

def originCheck (q r : String) : Bool :=
  let qd := parseQuad q
  checkCtx qd && checkRef r && originCheckCore (mkEnv qd (parseRef r))

end LJCheck
