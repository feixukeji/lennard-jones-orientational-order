import LJCheck.Model

/-!
# Checkers for the explicit local constants (N1), (N2)

With `w = V - h` in the variable `s = |x|²/a²` one has `w(s) = e^{-πθs} F₁(s)`.  We check
`F₁(s) ≥ η e^{πθs}` away from the shells `s = 1, 3`, and `F₁(s) ≥ κ₁ e^{πθs} (s-1)²` near `s = 1`.
Radii of node cells and cell centres are in units `2^-13`, end points of intervals in `2^-12`.
-/

namespace LJCheck

/-- `η = 3.497·10⁻⁶`. -/
def etaR : RB := RB.ofFrac 3497 1000000000
/-- `κ₁ = 4.70`. -/
def kap1R : RB := RB.ofFrac 47 10

/-- Upper bound (scaled) for `c e^{πθs}` on `s ≤ hi/8192`. -/
def growth (c : RB) (hi : Nat) : Int := (c * rbexp (pthR * RB.ofFrac (hi : Int) 8192)).hi

/-- `F₁(s) > η e^{πθs}` on a cell. -/
def valCheckQ (E : Env) (cn rn : Nat) : Bool :=
  cellOk cn rn &&
  match fJet E 0 cn rn KT, fRem E 0 cn rn KT with
  | some a, some B => decide (growth etaR (cn + rn) < lbVal a (hErr cn rn KT) B KT)
  | _, _ => false

/-- The same on `[lo, hi]` (units `2^-12`), adaptive bisection. -/
def checkRegQ (E : Env) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, lo, hi =>
    (decide (lo ≤ hi) && decide (6 * (hi - lo) ≤ lo + hi) && valCheckQ E (lo + hi) (hi - lo)) ||
    (decide (lo + 1 < hi) && checkRegQ E f lo ((lo + hi) / 2) &&
      checkRegQ E f ((lo + hi) / 2) hi)

/-- `F₁(s) ≥ M (s-m)² / (ρ² 2^80)` for `|s-m| ≤ ρ = rn/8192`. -/
def quadCheck (E : Env) (m rn : Nat) (M : Int) : Bool :=
  cellOk (8192 * m) rn &&
  match fJet E 0 (8192 * m) rn KT, fRem E 0 (8192 * m) rn KT with
  | some a, some B => decide (2 * M < lbSecond a (hErr (8192 * m) rn KT) B KT)
  | _, _ => false

/-- `F₁(s) ≥ η e^{πθs}` for `r0/8192 ≤ |s-m| ≤ r1/8192`. -/
def ringCheck (E : Env) (m r0 r1 : Nat) : Bool :=
  decide (0 < r0) &&
  quadCheck E m r1 (growth etaR (8192 * m + r1) * (r1 * r1 : Nat) / ((r0 * r0 : Nat) : Int) + 1)

def ringsCheck (E : Env) (m : Nat) : Bool :=
  ringCheck E m 163 172 && ringCheck E m 172 184 && ringCheck E m 184 200 &&
  ringCheck E m 200 224 && ringCheck E m 224 256

/-- (N2) on `|s-1| ≤ 164/8192`. -/
def kap1Check (E : Env) : Bool :=
  quadCheck E 1 164 (growth kap1R (8192 + 164) * (164 * 164 : Nat) / ((8192 * 8192 : Nat) : Int) + 1)

def localCore (E : Env) : Bool :=
  checkRegQ E 40 512 3968 && ringsCheck E 1 && checkRegQ E 40 4224 12160 && ringsCheck E 3 &&
  checkRegQ E 40 12416 16128 && kap1Check E

def localCheck (q r : String) : Bool :=
  let qd := parseQuad q
  checkCtx qd && checkRef r && localCore (mkEnv qd (parseRef r))

end LJCheck
