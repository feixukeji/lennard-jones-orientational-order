import Orient.Table
import Orient.Records
import Orient.Limit

/-! Proof obligations in paper order. `Design` is shared construction data:
the numerical range, the actual functions of §§2–8 and the encoder. It has
no proof fields. In particular the hypotheses below do not quantify over
arbitrary choices of the tests, extensions, or conditional labels. -/
noncomputable section
open Filter Topology MeasureTheory LJ LJ.Local LJ.Exp Set
namespace Orient

structure Design where
  range : Set Params
  run : Params → Correction → Run
  book : Params → Correction → Book

def Params.Thin (a : Params) (U : Correction) :=
  ThinAt a.w a.β a.μ a.η a.Linit a.Cthin a.cthin U

def Params.Valid (a : Params) :=
  InWindow a.w a.t ∧ 0 < a.q ∧ 0 < a.η ∧ 1 < a.tlo ∧ a.tlo < a.t ∧ a.t < a.thi ∧
  0 < a.τ ∧ 0 < a.b ∧ 0 < a.ε ∧ 0 < a.deepFactor ∧ 0 < a.normBudget ∧ 0 < a.Lstar ∧
  1 < a.B ∧ 0 < a.lam ∧ 0 < a.κ ∧ 0 < a.d ∧ 0 < a.c₃ ∧ 0 < a.c₄ ∧
  a.rateCost*a.κ ≤ a.c₃/4 ∧
  a.Cthin * Real.exp (-a.cthin*a.β) ≤ a.budget 0

/-- Table 1. First give the thinning constants, then fix the geometry,
strip subdivision and B together with c₀ and c₃, before choosing λ.
The small gains may depend on λ and κ but precede d. The final threshold
can be increased independently of j, β and the actual chemical potential. -/
def Calibration (D : Design) : Prop :=
  ∀ w, ∀ᶠ a in table w, a ∈ D.range ∧ a.Valid ∧ a.Cold

def Start (D : Design) :=
  ∀ a ∈ D.range, a.Valid → a.Cold → ∀ U, a.Thin U →
    (D.run a U).a = a ∧ (D.run a U).U 0 = U

def Task (D : Design) (goal : Run → Book → Prop) : Prop :=
  ∀ a ∈ D.range, a.Valid → a.Cold → ∀ U, a.Thin U →
    goal (D.run a U) (D.book a U)

/-- A block with additional asymptotic constants must work throughout a
tail of Table 1; it may not choose an isolated parameter or a special U. -/
def Uniform (D : Design) (goal : Run → Book → Prop) : Prop :=
  ∀ w, ∀ᶠ a in table w, a ∈ D.range → a.Valid → a.Cold → ∀ U, a.Thin U →
    goal (D.run a U) (D.book a U)

def keepBits (k : ℕ) (X : Cloud) : Cloud :=
  open Classical in X.image fun a => (a.1, a.2.filter (· ≤ k))

def Gates (r : Run) (j : ℕ) :=
  ∀ p : Period, r.a.minL j ≤ p.L → ∀ X, r.sectorOK j p X →
    (∀ i < j, r.U i p X = r.U i p (keepBits (r.a.topBit i) X) ∧
      r.exitRate i p X = r.exitRate i p (keepBits (r.a.topBit i) X)) ∧
    (∀ Y, r.sectorOK j p Y → (points X).val = (points Y).val →
      ∀ x ∈ X, ∀ k ≤ r.a.topBit j, r.gate p X x.1 k = r.gate p Y x.1 k ∧
        r.survival p X x.1 k = r.survival p Y x.1 k) ∧
    (∀ x ∈ X, ∀ k ≤ r.a.topBit j, r.gate p X x.1 k ∈ Icc 0 1 ∧
      r.survival p X x.1 k ∈ Icc 0 1 ∧
      (∀ z ∈ r.args p X x.1 k, 0 ≤ z) ∧
      (r.gate p X x.1 k = 1 → k ∉ x.2 → 0 < r.W j p X →
        ∀ z ∈ r.args p X x.1 k, z < 1) ∧
      (r.gate p X x.1 k = 1 → k ∉ x.2 → r.bit p X x k = r.survival p X x.1 k)) ∧
    (r.a.radius j ≤ p.L → ∀ z ∈ p.domain,
      0 ≤ r.prelim j p z X ∧
      ∑ A ∈ X.powerset, (∑' f : r.labels j (X \ A),
        r.old j p (z,X \ A,f) A) = r.prelim j p z X/(1+r.prelim j p z X))

def Walls (D : Design) : Prop := Charts → Task D fun r _ =>
  ∀ j, r.Input j → r.Spaced j → Gates r j

def Static (D : Design) : Prop := Charts → Uniform D fun r _ =>
  ∀ j, r.Input j → r.Spaced j → StaticBound r j

def Coding (D : Design) : Prop := Rigidity → Charts → Uniform D fun r B =>
  ∀ j, r.Input j → r.Spaced j → Gates r j → Encoding r j B

/-- (Fbound) for arbitrary zero-bit corrections, not just successive U_i. -/
def BranchStability (D : Design) : Prop := BrascampLieb → CommonNoise →
  Uniform D fun r _ => Stability r

/-- Split 4.3 before choosing the spacing; no appeal to 5.1 or to j+1. -/
def Vibration (D : Design) : Prop := Rigidity → BrascampLieb → CommonNoise → MidpointTransport →
  Charts → Uniform D fun r B => Stability r → ∀ j, r.Input j →
    FreeEnergy r j ∧ (r.Spaced j → Encoding r j B → Comparison r j B)

def Spacing (D : Design) : Prop := Task D fun r _ =>
  ∀ j, r.Input j → FreeEnergy r j → r.Spaced j

def Total (D : Design) : Prop := Rigidity → Charts → Uniform D fun r B =>
  ∀ j, r.Input j → r.Spaced j → Gates r j → FreeEnergy r j → StaticBound r j →
    Encoding r j B → Comparison r j B → r.Rare j

def Localization (D : Design) : Prop := Charts → Uniform D fun r _ =>
  ∀ j, r.Input j → r.Spaced j → Gates r j → FreeEnergy r j → r.Four j

def Exchanges (D : Design) : Prop := BrascampLieb → MidpointTransport → Uniform D fun r _ =>
  ∀ j, r.Input j → r.Spaced j → Gates r j → FreeEnergy r j → r.Four j → r.Rare j → r.Ratio j

def Incoming (D : Design) : Prop := Uniform D fun r _ =>
  ∀ j, r.Input j → r.Spaced j → Gates r j → r.Four j → r.Ratio j → r.Inflow j

def Propagation (D : Design) : Prop := Uniform D fun r _ =>
  ∀ j, r.Input j → r.Spaced j → Gates r j → r.Four j → r.Inflow j → r.Propagated j

/-- Closure includes the plane limit through order six, with no control
of the increment of a seventh derivative. -/
def Closure (D : Design) : Prop := Task D fun r _ =>
  ∀ j, r.Input j → (∀ i ≤ j, r.Inflow i ∧ r.Propagated i) → r.Input (j+1)

def Dynamics (D : Design) : Prop := Uniform D fun r _ =>
  ∀ j, r.Input j → r.Spaced j → Gates r j →
    (∀ i < j, Gates r i ∧ r.Four i ∧ r.Ratio i ∧ r.Inflow i ∧ r.Propagated i) →
    ∀ p, r.reference j p → r.Coupling j p ∧ r.JumpBounds j p

def PartitionLower (D : Design) : Prop := BrascampLieb → Uniform D fun r _ =>
  ∀ j, r.Input j → r.Spaced j → Gates r j → FreeEnergy r j →
    ∀ p, r.reference j p → r.Lower j p

def SquareTransfer (D : Design) : Prop := Rigidity → Charts → Uniform D fun r _ =>
  ∀ s : ℕ, 0 < s → ∀ᶠ j in atTop, r.Spaced j → ∀ p, r.reference j p →
    r.Coupling j p → r.Few j p →
    let P := p.gas r.a.w.m r.a.w.n r.a.β r.a.μ
    loss r.a.ℓ r.a.q s P ≤ r.a.C *
      ((∫ S, errorSq r.a.ℓ r.a.q S ∂P) + 1/r.a.β + r.probBad j p)

end Orient
