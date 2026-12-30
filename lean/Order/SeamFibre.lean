import Order.CoreMeasure
import Order.StripCoordinates
import Order.TrialMeas
import Order.LabelIntegration
import Order.LiftIntegration

noncomputable section
open LJ LJ.Local MeasureTheory Real
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

def trialSet (r : Run) (j : ℕ) (p : Period) (ν : Channel) (o t : Bool) (e : Seam) :=
  if t then e ∈ r.seams j p ν
  else if o then initialSource r j p ν e else finalRefill r j p ν e

def seamWeight (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (o t : Bool)
    (D : Cloud) (X : supplySpace (r.a.R j) o t) : ℝ≥0∞ :=
  let e := outputSeam r j p q ν o t D (extendByZero (supplied (r.a.R j) o t) X)
  if trialSet r j p ν o t e then ENNReal.ofReal (exp (r.logWeight j p q ν e)) else 0

def scaledInput (a : Params) (j : ℕ) (l : ℝ) (p : Period) (ν : Channel) {o t : Bool}
    (X : supplySpace (a.R j) o t) : supplySpace (a.R j) o t :=
  fun i => √a.β • (rotP (angle (a.R j) p ν)).symm (X i - motion (a.R j) l p ν i)

def physicalWeight (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (o t : Bool)
    (D : Cloud) (Y : supplySpace (r.a.R j) o t) : ℝ≥0∞ :=
  ENNReal.ofReal (r.a.β^(supplied (r.a.R j) o t).card) *
    seamWeight r j p q ν o t D (scaledInput r.a j (r.spacing j) p ν Y)

def fibreMass (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (o t : Bool) (A : Cloud) :=
  let b := if t then q else p
  let B := coreWindow r j p ν o
  let z := centre (r.a.R j) p ν
  ∑' x : supplySpace (r.a.R j) o t, if Function.Injective x ∧ zeroLabels x ⊆ A then
    liftedDensity b z B (physicalWeight r j p q ν o t) (A \ zeroLabels x) x else 0

def seamMass (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (o t : Bool) :=
  ∫⁻ X, ∫⁻ d, seamWeight r j p q ν o t (Evo.Dyn.draw d) X ∂coreVol r j p ν o

def trialDomain (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (t : Bool) :=
  if t then q.domain else r.polygon j p ν

theorem scaled_read {a : Params} {j : ℕ} {l : ℝ} {p : Period} {ν : Channel}
    {o t : Bool} (hb : 0 < a.β) (X : supplySpace (a.R j) o t) (v : supplied (a.R j) o t) :
    physical a j l p ν (extendByZero (supplied (a.R j) o t) (scaledInput a j l p ν X)) v = X v := by
  have eq : extendByZero (supplied (a.R j) o t) (scaledInput a j l p ν X) v.val =
      scaledInput a j l p ν X v := congrFun (restrict_extend _ _) v
  rw [physical,eq,scaledInput,map_smul,LinearIsometryEquiv.apply_symm_apply,
    inv_smul_smul₀ (sqrt_pos.mpr hb).ne',add_sub_cancel]

end Orient.Swap.Str
