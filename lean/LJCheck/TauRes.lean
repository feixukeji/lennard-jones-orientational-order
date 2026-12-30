import LJCheck.Tau

/-!
# Residuals of the 15 fundamental solutions at the nodes

The phases `e^{iπ f_r m}` are powers of `e^{iπ f_r}`: the table of powers of `e^{iπ f_r / 8192}` used
for the cells loses too many digits at the large nodes.
-/

namespace LJCheck

/-- `iπ f_r` -/
def nodeG (X : Ctx) : Array CB := memo (2 * X.npt) (fun r => (CB.mulRB piR (freqH X r)).mulI)

/-- The powers `e^{iπ f_r 2^j}`, `j ≤ 9`. -/
def nodeTab (X : Ctx) (g : Array CB) : Array (Array CB) :=
  memo (2 * X.npt) (fun r => sqTab (cbexp (aget g r)) 9)

/-- `e^{iπ f_r m}` and `iπ f_r e^{iπ f_r m}`. -/
def nodeCol (X : Ctx) (g : Array CB) (t : Array (Array CB)) (m : Nat) : Array (Array CB) :=
  let n := 2 * X.npt
  let p := memo n (fun r => powBits (aget t r) 9 0 m)
  let d := memo n (fun r => aget p r * aget g r)
  memo 2 (fun k => if k = 0 then p else d)

/-- Values and slopes of the 30 reference functions at the node `m`; entry `2 f + k`. -/
def nodeJets (E : TEnv) (g : Array CB) (t : Array (Array CB)) (m : Nat) : Array RB :=
  let P := nodeCol E.X g t m
  let ps := memo 2 (fun k => rowStat (aget P k) (2 * E.X.npt))
  memo (30 * 2) (fun x => dotJet E (x / 2) (aget P (x % 2)) (aget ps (x % 2)))

/-- Is the value (`j = 0`) or the slope (`j = 1`) of the target of the function `f` at `m` equal
to one? -/
def tgtInd (f m j : Nat) : Bool :=
  decide (3 ≤ f) && decide (f < 15) && decide ((f - 3) % 2 = j) && decide (tauNode ((f - 3) / 2) = m)

def tauTerm (J : Array RB) (f m : Nat) : Int :=
  let iq := RB.inv (qR (m % 12))
  let a0 := aget J (2 * f) - (if tgtInd f m 0 then RB.ofInt 1 else RB.zero)
  let a1 := aget J (2 * f + 1) - (if tgtInd f m 1 then RB.ofInt 1 else RB.zero)
  (a0 * iq).absHi + ((a1 - dR (m % 12) * a0) * iq).absHi

/-- The residuals are at most `8 · 10⁻¹²`. -/
def tauResOk (E : TEnv) : Bool :=
  let g := nodeG E.X
  let t := nodeTab E.X g
  let JJ := memo 138 (fun i => nodeJets E g t (nodeNat i))
  allUpto (fun f => decide (sumInt (fun i => tauTerm (aget JJ i) f (nodeNat i)) 138 ≤
    unit / 125000000000)) 30

def tauRes (qs rs : String) : Bool :=
  let q := parseQuad qs
  let r := parseRefT rs
  checkCtx q && checkRefT r && allUpto (fun k => (qR k).pos) 12 && tauResOk (mkTEnv q r)

end LJCheck
