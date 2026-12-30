import Order.SeamLaw

noncomputable section
open LJ MeasureTheory Real
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

def pairLaws {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
    (X : SeamLaw (run a U) j p q ν true false)
    (Y : SeamLaw (run a U) j p q ν false true) (n : ℕ) : FieldLaws a j n :=
  ⟨X.read n,Y.read n,X.read_prob n,Y.read_prob n,X.bounded n,Y.bounded n⟩

abbrev trialRest (a : Params) (j n : ℕ) (both o t : Bool) :=
  otherSpace (a.R j) (n+1) both o t × coreSpace a j

def trialVol (r : Run) (j n : ℕ) (p : Period) (ν : Channel) (both o t : Bool) :
    Measure (trialRest r.a j n both o t) :=
  (otherVol (r.a.R j) (n+1) both o t (size r.a j)).prod (coreVol r j p ν o)

instance trialVol_finite (r : Run) (j n : ℕ) (p : Period) (ν : Channel) (both o t : Bool) :
    IsFiniteMeasure (trialVol r j n p ν both o t) := by
  have : IsFiniteMeasure (otherVol (r.a.R j) (n+1) both o t (size r.a j)) :=
    ⟨by rw [otherVol,Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  unfold trialVol
  infer_instance

structure TrialSplit (r : Run) (j n : ℕ) (p q : Period) (ν : Channel) (both : Bool)
    (F : Coordinates r.a j (n+1) both) where
  J : ℝ
  pos : 0 < J
  E : ∀ o t, seamSpace r.a j o t ≃ᵐ (Vec F.white.dim × trialRest r.a j n both o t)
  encode : ∀ o t x, E o t x = (F.white.project (fieldRead r.a j o t x),
    otherRead (r.a.R j) (n+1) both o t x.1,x.2)
  vol : ∀ o t, (seamVolume r j p ν o t).map (E o t) =
    ENNReal.ofReal J • volume.prod (volume.prod (coreVol r j p ν o))
  cost : ∀ o t, Measurable (seamCost r j p q ν o t)
  event : ∀ o t, MeasurableSet (seamEvent r j p q ν o t)

namespace TrialSplit
variable {r : Run} {j n : ℕ} {p q : Period} {ν : Channel} {both : Bool}
  {F : Coordinates r.a j (n+1) both} (S : TrialSplit r j n p q ν both F)

def system (o t : Bool) : System F.white.dim :=
  ⟨⟨trialRest r.a j n both o t,inferInstance,trialVol r j n p ν both o t,inferInstance⟩,
    fun z => seamCost r j p q ν o t ((S.E o t).symm z) - log S.J,
    ((S.cost o t).comp (S.E o t).symm.measurable).sub_const _⟩

def decode (o t : Bool) (z : Vec F.white.dim × trialRest r.a j n both o t) :=
  seamRead r j p q ν o t ((S.E o t).symm z)

end TrialSplit
end Orient.Swap.Str
