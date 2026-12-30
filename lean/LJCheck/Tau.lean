import LJCheck.Model

/-!
# Checkers for the one-parameter family of profiles

Everything here is computation on balls; the meaning is proved in `LJ/Num/Tau*.lean`.

The targets are `T(s) = e^{πθs - t(s-1)} (A + B(s-1) + C(s-1)²)` for the first list and `0` for the
second one.  The interpolant is a combination of 15 fundamental solutions; its coefficients, `t`,
`A`, `B`, `C` are Taylor models in a variable `ζ ∈ [-1, 1]`.  A *row* is one of the functions
`T - H₁`, `H₂` of a piece of the parameter range.
-/

namespace LJCheck

/-! ## Taylor models of degree 3 on `[-1, 1]` -/

structure TM where
  c0 : RB
  c1 : RB
  c2 : RB
  c3 : RB
  deriving Inhabited

namespace TM
def const (a : RB) : TM := ⟨a, RB.zero, RB.zero, RB.zero⟩
def aff (a b : RB) : TM := ⟨a, b, RB.zero, RB.zero⟩
def add (a b : TM) : TM := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩
def neg (a : TM) : TM := ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩
def smul (c : RB) (a : TM) : TM := ⟨c * a.c0, c * a.c1, c * a.c2, c * a.c3⟩
def mulInt (k : Int) (a : TM) : TM :=
  ⟨a.c0.mulInt k, a.c1.mulInt k, a.c2.mulInt k, a.c3.mulInt k⟩
def divNat (a : TM) (k : Nat) : TM := ⟨a.c0.divNat k, a.c1.divNat k, a.c2.divNat k, a.c3.divNat k⟩
def widen (a : TM) (e : Nat) : TM := ⟨a.c0.widen e, a.c1, a.c2, a.c3⟩
def mul (a b : TM) : TM :=
  ⟨(a.c0 * b.c0).widen ((a.c1 * b.c3).absHi + (a.c2 * b.c2).absHi + (a.c3 * b.c1).absHi +
      (a.c2 * b.c3).absHi + (a.c3 * b.c2).absHi + (a.c3 * b.c3).absHi).toNat,
    a.c0 * b.c1 + a.c1 * b.c0,
    a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0,
    a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0⟩
/-- `e^{p + qζ}`. -/
def expAff (p q : RB) : TM :=
  let q2 := (q * q).divNat 2
  let aq := absB q
  let r := (aq * aq * (aq * aq)).divNat 24 * rbexp aq
  smul (rbexp p) ⟨(RB.ofInt 1).widen r.hi.toNat, q, q2, (q2 * q).divNat 3⟩
/-- Enclosure of all values; sharp if the linear term dominates. -/
def coll (a : TM) : RB :=
  if 2 * a.c2.absHi + 3 * a.c3.absHi ≤ (a.c1.mid.natAbs : Int) - a.c1.rad then
    (a.c0 + a.c2).widen (a.c1 + a.c3).absHi.toNat
  else (a.c0 + a.c2.divNat 2).widen (a.c1.absHi + (a.c2.divNat 2).absHi + a.c3.absHi).toNat
instance : Add TM := ⟨add⟩
instance : Mul TM := ⟨mul⟩
instance : Neg TM := ⟨neg⟩
end TM

/-! ## The fundamental solutions -/

/-- The nodes with nonzero data. -/
def tauNode : Nat → Nat
  | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 7 | 4 => 9 | _ => 12

instance : Inhabited Coef := ⟨⟨#[], #[]⟩⟩
instance : Inhabited ListD := ⟨⟨RB.zero, RB.zero, RB.zero, default⟩⟩

def parseRefT (s : String) : Array (Coef × Coef) :=
  let a := parseInts s
  memo 15 (fun b => (⟨a.extract (556 * b) (556 * b + 139), a.extract (556 * b + 139) (556 * b + 278)⟩,
    ⟨a.extract (556 * b + 278) (556 * b + 417), a.extract (556 * b + 417) (556 * b + 556)⟩))

def isB (b j : Nat) : RB := if b = j then RB.ofInt 1 else RB.zero

/-- The two lists of the `b`-th fundamental solution. -/
def tauL1 (r : Array (Coef × Coef)) (b : Nat) : ListD := ⟨isB b 2, isB b 0, isB b 1, (aget r b).1⟩
def tauL2 (r : Array (Coef × Coef)) (b : Nat) : ListD := ⟨RB.zero, RB.zero, RB.zero, (aget r b).2⟩

/-- First and second list of the pair with number `f < 30`. -/
def lstP (r : Array (Coef × Coef)) (f : Nat) : ListD := if f < 15 then tauL1 r f else tauL2 r (f - 15)
def lstQ (r : Array (Coef × Coef)) (f : Nat) : ListD := if f < 15 then tauL2 r f else tauL1 r (f - 15)

structure TEnv where
  X : Ctx
  /-- Spectral masses of `H₁` of the solutions `0, …, 14`, then of `H₂`. -/
  mu : Array (Array CB)
  st : Array (Nat × Nat)
  Vp : Array RB
  Vq : Array RB

/-- Bound for the distance of the reference lists to the exact ones. -/
def tauDelta : RB := RB.ofFrac 1 1000000000

/-- `25|C| + 198(|c₀| + |d₀| + ‖x‖)`. -/
def bigVT (L : ListD) : RB :=
  absB L.C |>.mulInt 25 |>.add ((absB L.c0 + absB L.d0 + normRef L.co + tauDelta).mulInt 198)

def mkTEnv (q : Quad) (r : Array (Coef × Coef)) : TEnv :=
  let X := @mkCtx ljPotB q
  let mp := memo 30 (fun f => memo (6 * X.nq) (mass X (lstP r f)))
  let mu := memo 30 (fun f => memo (2 * X.npt)
    (muH X (lstP r f) (lstQ r f) (aget mp f) (aget mp ((f + 15) % 30))))
  { X := X
    mu := mu
    st := memo 30 (fun f => rowStat (aget mu f) (2 * X.npt))
    Vp := memo 30 (fun f => bigVT (lstP r f))
    Vq := memo 30 (fun f => bigVT (lstQ r f)) }

def checkRefT (r : Array (Coef × Coef)) : Bool :=
  allUpto (fun f => checkNorm (lstP r f).co) 30

/-! ## Jets -/

/-- Number of Taylor coefficients. -/
def KU : Nat := 16

/-- `198 (π^k + 2.9 · 11.73^k e^{-0.1877 c}) ρ^k / k!`. -/
def hUnit (cn rn K : Nat) : Array RB :=
  let e := rbexp (-(kenvR * RB.ofFrac (cn : Int) 8192))
  let rho := RB.ofFrac (rn : Int) 8192
  let a := expSeq (RB.ofInt 1) (piR * rho)
  let b := expSeq (RB.ofInt 1) (c1173 * rho)
  memo K (fun k => (aget a k + c29 * aget b k * e).mulInt 198)

/-- `(iπ f_r ρ)^k / k! e^{iπ f_r c}`, `k < K`. -/
def phaseCol (X : Ctx) (cn rn K : Nat) : Array (Array CB) :=
  let n := 2 * X.npt
  let rho := RB.ofFrac (rn : Int) 8192
  let seqs := memo n (fun r =>
    let g := (CB.mulRB rho (CB.mulRB piR (freqH X r))).mulI
    iterArr (powBits (tabH X r) 22 0 cn) (fun k v => (v * g).divNat (k + 1)) (K - 1))
  memo K (fun k => memo n (fun r => aget (aget seqs r) k))

/-- `Re ∑_r μ_r P_r` for the function `f` and a column `P` of phases with statistics `p`; the
radius includes the quadrature error. -/
def dotJet (E : TEnv) (f : Nat) (P : Array CB) (p : Nat × Nat) : RB :=
  let n := 2 * E.X.npt
  let s := aget E.st f
  ⟨shr (dotRe (aget E.mu f) P n), (s.1 * p.2 + p.1 * s.2 + n * s.2 * p.2) >>> (80 : Nat) + 3⟩

/-- Scaled jets of the 30 reference functions at `cn / 8192`; entry `K f + k`. -/
def refJets (E : TEnv) (cn rn K : Nat) : Array RB :=
  let P := phaseCol E.X cn rn K
  let ps := memo K (fun k => rowStat (aget P k) (2 * E.X.npt))
  memo (30 * K) (fun x => dotJet E (x / K) (aget P (x % K)) (aget ps (x % K)))

/-- Scaled jets of the exact fundamental functions. -/
def fundJets (E : TEnv) (cn rn K : Nat) : Array RB :=
  let J := refJets E cn rn K
  let u := hUnit cn rn K
  let e := memo K (fun k => (tauDelta * aget u k).hi.toNat)
  memo (30 * K) (fun x => (aget J x).widen (aget e (x % K)))

/-- Bounds for the `K`-th scaled Taylor coefficients on the cell. -/
def fundRem (E : TEnv) (cn rn K : Nat) : Array RB :=
  let e := rbexp (-(kenvR * RB.ofFrac ((cn - rn : Nat) : Int) 8192))
  let rho := RB.ofFrac (rn : Int) 8192
  let a := aget (expSeq (RB.ofInt 1) (piR * rho)) K
  let b := aget (expSeq (RB.ofInt 1) (c1173 * rho)) K
  memo 30 (fun f => aget E.Vp f * a + aget E.Vq f * c29 * b * e)

/-! ## Targets -/

structure Tgt where
  tm : RB
  tr : RB
  A : TM
  B : TM
  C : TM
  deriving Inhabited

/-- `(cn / 8192) - 1`. -/
def xRB (cn : Nat) : RB := RB.ofFrac ((cn : Int) - 8192) 8192

/-- Scaled Taylor coefficients of `e^{πθs - t(s-1)}` at `cn / 8192`. -/
def expJetT (T : Tgt) (cn rn K : Nat) : Array TM :=
  let x := xRB cn
  let rho := RB.ofFrac (rn : Int) 8192
  iterArr (TM.expAff (pthR * RB.ofFrac (cn : Int) 8192 - T.tm * x) (-(T.tr * x)))
    (fun k v => (v * TM.aff ((pthR - T.tm) * rho) (-(T.tr * rho))).divNat (k + 1)) (K - 1)

/-- Scaled Taylor coefficients of the target at `cn / 8192`. -/
def tgtJet (T : Tgt) (cn rn K : Nat) : Array TM :=
  let x := xRB cn
  let rho := RB.ofFrac (rn : Int) 8192
  let E := expJetT T cn rn K
  let q0 := T.A + TM.smul x T.B + TM.smul (x * x) T.C
  let q1 := TM.smul rho (T.B + TM.smul (x.mulInt 2) T.C)
  let q2 := TM.smul (rho * rho) T.C
  memo K (fun k =>
    if k = 0 then aget E 0 * q0
    else if k = 1 then aget E 1 * q0 + aget E 0 * q1
    else aget E k * q0 + aget E (k - 1) * q1 + aget E (k - 2) * q2)

/-- Bound for the `K`-th scaled Taylor coefficient of the target on the cell, `K ≥ 2`. -/
def tgtRem (T : Tgt) (cn rn K : Nat) : RB :=
  let x := xRB cn
  let rho := RB.ofFrac (rn : Int) 8192
  let E0 := absB (TM.expAff (pthR * RB.ofFrac (cn : Int) 8192 - T.tm * x) (-(T.tr * x))).coll
  let g := absB (TM.aff ((pthR - T.tm) * rho) (-(T.tr * rho))).coll
  let y := absB x + rho
  let G := expSeq (E0 * rbexp g) g
  let A := absB T.A.coll
  let B := absB T.B.coll
  let C := absB T.C.coll
  aget G K * (A + B * y + C * (y * y)) + aget G (K - 1) * (rho * (B + C * y.mulInt 2)) +
    aget G (K - 2) * (rho * rho * C)

/-! ## Rows -/

structure Row where
  /-- `true`: the target is present. -/
  hasT : Bool
  T : Tgt
  /-- Coefficients of the 30 fundamental functions; absent ones are zero. -/
  co : List (Nat × TM)
  /-- Treatment of `[0, 1/32]`: `0` value, `1` derivative, `2` derivative without target, with the
  slope `1000`. -/
  org : Nat
  /-- At the nodes `n ≥ 3`: `true` if the target is used, otherwise `slack ≥ -T''`. -/
  secT : Bool
  slack : RB
  deriving Inhabited

/-- Bound for the norm of the part of the solution coming from the nodes `n ≥ 13`. -/
def tauY : RB := RB.ofFrac 4 100000000

/-- Scaled Taylor coefficients of a row (without the error of the far nodes). -/
def rowJet (R : Row) (useT : Bool) (J : Array RB) (TJ : Array TM) (K : Nat) : Array RB :=
  memo K (fun k =>
    (R.co.foldl (fun v p => v + TM.smul (aget J (K * p.1 + k)) p.2)
      (if useT then aget TJ k else TM.const RB.zero)).coll)

def rowRem (R : Row) (useT : Bool) (B : Array RB) (cn rn K : Nat) : Int :=
  ((R.co.foldl (fun v p => v + absB p.2.coll * aget B p.1)
    (if useT then tgtRem R.T cn rn K else RB.zero)) + tauY * aget (hUnit (cn - rn) rn (K + 1)) K).hi

/-- Lower bound for `ρ F'` on the cell. -/
def lbDeriv (a : Array RB) (err : Array Int) (B : Int) (K : Nat) : Int :=
  (aget a 1).lo - aget err 1 -
    sumInt (fun i => ((i + 2 : Nat) : Int) * ((aget a (i + 2)).absHi + aget err (i + 2))) (K - 2) -
    (K : Int) * B

/-- Is the target used in this mode? -/
def useTgt (mode : Nat) (R : Row) : Bool :=
  R.hasT && (if mode = 0 then R.org != 2 else if mode = 3 then R.secT else true)

/-- What has to be positive. `mode = 0`: `[0, 1/32]`, `1`: values, `2`: second derivative at the
node `1`, `3`: second derivative at a node `≥ 3`. -/
def rowLb (mode : Nat) (R : Row) (a : Array RB) (err : Array Int) (rem : Int) (rn : Nat) : Int :=
  match mode with
  | 0 =>
    if R.org = 0 then lbVal a err rem KU
    else if R.org = 1 then lbDeriv a err rem KU
    else lbDeriv a err rem KU + (RB.ofFrac ((1000 * rn : Nat) : Int) 8192).lo
  | 1 => lbVal a err rem KU
  | 2 => lbSecond a err rem KU
  | _ =>
    if R.secT then lbSecond a err rem KU
    else lbSecond a err rem KU -
      (R.slack * (RB.ofFrac (rn : Int) 8192 * RB.ofFrac (rn : Int) 8192)).hi

def rowCheck (mode : Nat) (J B : Array RB) (err : Array Int) (cn rn : Nat) (R : Row) : Bool :=
  let useT := useTgt mode R
  let TJ := if useT then tgtJet R.T cn rn KU else #[]
  decide (0 < rowLb mode R (rowJet R useT J TJ KU) err (rowRem R useT B cn rn KU) rn)

def cellCheck (E : TEnv) (rows : List Row) (mode cn rn : Nat) : Bool :=
  decide (0 < rn) && decide (rn ≤ cn) && decide (rn ≤ 1024) && decide (cn + rn ≤ 737280) &&
  (let J := fundJets E cn rn KU
   let B := fundRem E cn rn KU
   let u := hUnit cn rn KU
   let err := memo KU (fun k => (tauY * aget u k).hi)
   rows.all (rowCheck mode J B err cn rn))

/-- Adaptive bisection of `[lo, hi]` (units `2^-12`). -/
def tauReg (E : TEnv) (rows : List Row) (mode : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, lo, hi =>
    (decide (hi ≤ lo + 1024) && cellCheck E rows mode (lo + hi) (hi - lo)) ||
    (decide (lo + 1 < hi) && tauReg E rows mode f lo ((lo + hi) / 2) &&
      tauReg E rows mode f ((lo + hi) / 2) hi)

/-- Half width of the interval around the node `m` (units `2^-12`). -/
def tauRad (m : Nat) : Nat := if m = 1 then 256 else 512

def tauCover (E : TEnv) (rows : List Row) : Nat → List Nat → Nat → Bool
  | prev, [], stop => tauReg E rows 1 40 prev stop
  | prev, m :: rest, stop =>
    tauReg E rows 1 40 prev (4096 * m - tauRad m) &&
      tauReg E rows (if m = 1 then 2 else 3) 40 (4096 * m - tauRad m) (4096 * m + tauRad m) &&
      tauCover E rows (4096 * m + tauRad m) rest stop

/-! ## The pieces -/

/-- The exponentials `e^{-(n - s) t}`, `n = 1, 3, 4, 7, 9, 12`. -/
def expTab (tm tr : RB) (s : Nat) : Array TM :=
  memo 6 (fun i => TM.expAff (-(tm.mulInt ((tauNode i - s : Nat) : Int)))
    (-(tr.mulInt ((tauNode i - s : Nat) : Int))))

def lin6 (e : Array TM) (c : Nat → Int) : TM :=
  TM.mulInt (c 0) (aget e 0) + TM.mulInt (c 1) (aget e 1) + TM.mulInt (c 2) (aget e 2) +
    TM.mulInt (c 3) (aget e 3) + TM.mulInt (c 4) (aget e 4) + TM.mulInt (c 5) (aget e 5)

/-- Numbers of lattice vectors, divided by 6. -/
def shellC : Nat → Int
  | 3 => 2 | _ => 1

/-- Bound for the shells `n ≥ 13`. -/
def tauTail : Nat := 1208925819614

/-- `∑ n^j c(n) e^{-(n-s)t} / 6`. -/
def sumM (e : Array TM) (j : Nat) : TM :=
  (lin6 e (fun i => shellC i * (tauNode i : Int) ^ j)).widen tauTail

/-- `(A, B)` for the direct profiles: `A = -m₀ + t (m₁ - m₀)`, `B = -t m₀`. -/
def dirTgt (tm tr : RB) : Tgt :=
  let e := expTab tm tr 1
  let t := TM.aff tm tr
  let m0 := sumM e 1
  let m1 := sumM e 2
  let B := -(t * m0)
  ⟨tm, tr, -m0 + t * m1 + B, B, TM.const RB.zero⟩

/-- `(A, B)` for the dual profiles: `A = N + N'`, `B = N`, `N = ∑_v (1 - t|v|²) e^{-t|v|²}`,
`N' = ∑_v |v|² (t|v|² - 2) e^{-t|v|²}`. -/
def dualTgt (tm tr : RB) : Tgt :=
  let e := expTab tm tr 0
  let t := TM.aff tm tr
  let s0 := TM.mulInt 6 (sumM e 0)
  let s1 := TM.mulInt 6 (sumM e 1)
  let s2 := TM.mulInt 6 (sumM e 2)
  let N := TM.const (RB.ofInt 1) + s0 + -(t * s1)
  ⟨tm, tr, N + t * s2 + TM.mulInt (-2) s1, N, TM.const RB.zero⟩

/-- Free data: `(c₀, d₀, C)` of the two lists, in units `10⁻⁶`. -/
def dirD : Nat → Int
  | 0 => -3374651 | 1 => 5000000 | 2 => -669910 | 3 => 5000000 | 4 => -5000000 | _ => 644179
/-- The free data of the dual profiles are `dualD0 t + dualD1`. -/
def dualD0 : Nat → Int
  | 0 => -3865345 | 1 => 2676908 | 2 => -200000 | 3 => 5000000 | 4 => 2196718 | _ => 200000
def dualD1 : Nat → Int
  | 0 => -5000000 | 1 => -3262468 | 2 => 0 | 3 => 2224088 | 4 => -1668042 | _ => 0

def mic (k : Int) : RB := RB.ofFrac k 1000000

/-- Values and slopes of the target at the six nodes. -/
def nodeVals (T : Tgt) : Array TM :=
  let J := memo 6 (fun i => tgtJet T (8192 * tauNode i) 8192 2)
  memo 12 (fun i => aget (aget J (i / 2)) (i % 2))

/-- The rows `T - H₁` and `H₂`. -/
def mkRows (T : Tgt) (d v : Array TM) (org1 org2 : Nat) (secT : Bool) (slack : RB) : List Row :=
  [⟨true, T, [(0, -aget d 0), (1, -aget d 1), (2, -aget d 2),
      (15, -aget d 3), (16, -aget d 4), (17, -aget d 5),
      (3, -aget v 0), (4, -aget v 1), (5, -aget v 2), (6, -aget v 3), (7, -aget v 4),
      (8, -aget v 5), (9, -aget v 6), (10, -aget v 7), (11, -aget v 8), (12, -aget v 9),
      (13, -aget v 10), (14, -aget v 11)], org1, secT, slack⟩,
   ⟨false, T, [(15, aget d 0), (16, aget d 1), (17, aget d 2),
      (0, aget d 3), (1, aget d 4), (2, aget d 5),
      (18, aget v 0), (19, aget v 1), (20, aget v 2), (21, aget v 3), (22, aget v 4),
      (23, aget v 5), (24, aget v 6), (25, aget v 7), (26, aget v 8), (27, aget v 9),
      (28, aget v 10), (29, aget v 11)], org2, true, slack⟩]

/-- A bounded piece `t = (tn + rn ζ)/1024`. -/
def dirPiece (tn rn : Nat) : List Row :=
  let T := dirTgt (RB.ofFrac (tn : Int) 1024) (RB.ofFrac (rn : Int) 1024)
  mkRows T (memo 6 (fun j => TM.const (mic (dirD j)))) (nodeVals T) 0 1 true RB.zero

def dualPiece (tn rn : Nat) : List Row :=
  let tm := RB.ofFrac (tn : Int) 1024
  let tr := RB.ofFrac (rn : Int) 1024
  let T := dualTgt tm tr
  mkRows T (memo 6 (fun j => TM.aff (mic (dualD0 j) * tm + mic (dualD1 j)) (mic (dualD0 j) * tr)))
    (nodeVals T) 1 0 true RB.zero

/-- `[-1/q, 1/q]` -/
def ball0 (q : Nat) : RB := RB.zero.widen (RB.ofFrac 1 q).hi.toNat

/-- `t ≥ 8`, direct profiles divided by `m₀`; comparison with `t = 8`, `ε = 0`. -/
def endDir : List Row :=
  let T : Tgt := ⟨RB.ofInt 8, RB.zero, TM.const (RB.ofInt (-1)), TM.const (RB.ofInt (-8)),
    TM.const RB.zero⟩
  let ea := rbexp pthR
  mkRows T (memo 6 (fun j => TM.const (mic (dirD j)))) (memo 12 (fun i => TM.const (
    if i = 0 then -ea + ball0 40000 else if i = 1 then -(pthR * ea) + ball0 5000
    else if i = 3 then ball0 1500 else ball0 10000))) 0 1 false (RB.ofFrac 1 100)

/-- `t ≥ 10`, dual profiles divided by `t N`, at `1/t = j/10`, `j = 0, 1`;
`N'/N = 11(1 + ζ)/10000`; comparison with the tangent at `1/t = 1/10`. -/
def endDual (j : Nat) : List Row :=
  let z := RB.ofFrac (j : Int) 10
  let k := RB.ofInt ((j : Int) - 1)
  let u := TM.aff (RB.ofFrac 10011 10000) (RB.ofFrac 11 10000)
  let T : Tgt := ⟨RB.ofInt 10, RB.zero, TM.smul z u, TM.const z + TM.smul k u, TM.const k⟩
  let ea := rbexp pthR
  mkRows T (memo 6 (fun i => TM.const (mic (dualD0 i) + z * mic (dualD1 i))))
    (memo 12 (fun i =>
      if i = 0 then TM.smul (ea * z) u
      else if i = 1 then TM.smul ea (TM.smul (pthR * z - RB.ofInt 1) u + TM.const z)
      else TM.const (ball0 1000000))) 2 0 false RB.zero

/-- The pieces `(center, half width)` in units `1/1024`; they cover `[3714/1024, 8]` and
`[3714/1024, 10]`. -/
def piecesDir : List (Nat × Nat) :=
  [(3908, 194), (4322, 220), (4792, 250), (5323, 281), (5890, 286), (6462, 286), (7034, 286),
   (7606, 286), (8178, 286)]
def piecesDual : List (Nat × Nat) :=
  [(3761, 47), (3909, 101), (4126, 116), (4373, 131), (4654, 150), (4974, 170), (5340, 196),
   (5757, 221), (6228, 250), (6765, 287), (7374, 322), (8040, 344), (8752, 368), (9509, 389),
   (10307, 409)]

def allRows : List Row :=
  piecesDir.flatMap (fun p => dirPiece p.1 p.2) ++ endDir ++
  piecesDual.flatMap (fun p => dualPiece p.1 p.2) ++ endDual 0 ++ endDual 1

/-! ## The tail `s ≥ 89.5` -/

/-- An entry of the combined list of a row; `lst` is `lstP r` or `lstQ r`. -/
def combB (lst : Nat → ListD) (part : ListD → RB) (R : Row) : RB :=
  (R.co.foldl (fun v p => v + TM.smul (part (lst p.1)) p.2) (TM.const RB.zero)).coll

/-- `∑ |a_f| δ + ‖y‖`. -/
def rowEta (R : Row) : RB := R.co.foldl (fun v p => v + absB p.2.coll * tauDelta) tauY

def rowTail (r : Array (Coef × Coef)) (R : Row) : Bool :=
  let P := memo 30 (lstP r)
  let Q := memo 30 (lstQ r)
  let ac := memo 139 (fun k => absB (combB (aget P) (fun L => coefC L k) R))
  let ad := memo 139 (fun k => absB (combB (aget P) (fun L => coefD L k) R))
  let bc := memo 139 (fun k => absB (combB (aget Q) (fun L => coefC L k) R))
  let bd := memo 139 (fun k => absB (combB (aget Q) (fun L => coefD L k) R))
  let low := sumRB (fun k =>
    if n0Nat k ≤ 88 then
      aget ac k * RB.ofFrac 4 ((179 - 2 * n0Nat k) * (179 - 2 * n0Nat k)) +
        aget ad k * RB.ofFrac 2 (179 - 2 * n0Nat k)
    else RB.zero) 139
  let high := sumRB (fun k => if n0Nat k ≤ 88 then RB.zero else aget ac k + aget ad k) 139
  let nq := sumRB (fun k => aget bc k + aget bd k) 139
  let eta := rowEta R
  let Z := (high + eta).mulInt 198 * (piR * piR) +
    ((absB (combB (aget Q) (fun L => L.C) R)).mulInt 25 + (nq + eta).mulInt 198) *
      c29 * (c1173 * c1173) * rbexp (-(kenvR * RB.ofFrac 179 2)) + RB.ofFrac 1 1000
  decide (0 < (combB (aget P) (fun L => L.C) R - low - eta - Z).lo)

/-! ## The complete checks -/

def tauTailOk (rs : String) : Bool :=
  let r := parseRefT rs
  allRows.all (rowTail r)

def tauOrigin (qs rs : String) : Bool :=
  let q := parseQuad qs
  let r := parseRefT rs
  checkCtx q && checkRefT r && tauReg (mkTEnv q r) allRows 0 40 0 128

def tauChunk (qs rs : String) (prev : Nat) (nodes : List Nat) (stop : Nat) : Bool :=
  let q := parseQuad qs
  let r := parseRefT rs
  checkCtx q && checkRefT r && (let R := allRows; tauCover (mkTEnv q r) R prev nodes stop)

end LJCheck
