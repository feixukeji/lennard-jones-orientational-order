import LJCheck.Model

/-! The data of the pure power `r⁻¹²`, and the check of `H₂ > 0` on `[0, 1/256]`. -/

namespace LJCheck

/-- `A = 1`, `B = 0`, data `(0, 71/10)` and `(41/5, 0)`. -/
@[reducible] def purePotB : PotB where
  a6 := RB.ofInt 0
  a12 := RB.ofInt 1
  c1 := RB.ofInt 0
  d1 := RB.ofFrac 71 10
  c2 := RB.ofFrac 41 5
  d2 := RB.ofInt 0

/-- `H₂ > 0` on the cell of centre and radius `1/512`. -/
def posOriginCore [PotB] (E : Env) : Bool :=
  decide (0 < lbVal (hJet E.X E.mu2 16 16 KT) (hErr 16 16 KT) (hRem E.V2 E.V1 16 16 KT) KT)

def pureRes (q r : String) : Bool := @checkRes purePotB q r
def pureTail (r : String) : Bool := @checkTail purePotB r
def pureP (q : String) : Bool := @checkP purePotB q
def pureCells (q r : String) (side prev : Nat) (nodes : List Nat) (stop : Nat) : Bool :=
  @cellChunk purePotB q r side prev nodes stop
def pureOrigin (q r : String) : Bool :=
  let qd := parseQuad q
  checkCtx qd && checkRef r && @posOriginCore purePotB (@mkEnv purePotB qd (parseRef r))

end LJCheck
