import Order.SeamOutput
import Order.IdealGibbs
import Order.StripCoordinatesVolume
import Order.StripCoordinatesLabels

noncomputable section
open LJ LJ.Local MeasureTheory Finset
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

abbrev supplySpace (R : ℕ) (o t : Bool) := supplied R o t → Plane
abbrev otherSpace (R k : ℕ) (both o t : Bool) :=
  (supplied R o t \ strips R k both : Finset Lattice) → Plane

def otherVol (R k : ℕ) (both o t : Bool) (H : ℝ) :=
  (volume : Measure (otherSpace R k both o t)).restrict (Metric.closedBall 0 H)

def otherRead (R k : ℕ) (both o t : Bool) (X : supplySpace R o t) : otherSpace R k both o t :=
  restrict (supplied R o t \ strips R k both) (extendByZero (supplied R o t) X)

variable {a : Params} {j n : ℕ} {both : Bool}

theorem strip_coordinates (F : Coordinates a j (n+1) both) :
    let R := a.R j
    ∃ J : ℝ, 0 < J ∧ ∀ o t : Bool,
      ∃ E : supplySpace R o t ≃ᵐ (Vec F.white.dim × otherSpace R (n+1) both o t),
        (∀ X, E X = (F.white.project (extendByZero (supplied R o t) X),
          otherRead R (n+1) both o t X)) ∧
         (volume : Measure (supplySpace R o t)).map E =
           ENNReal.ofReal J • (volume.prod volume) := by
  intro R
  obtain ⟨J,hJ,vol⟩ := volume_factor F.white.coords.toContinuousLinearEquiv
  refine ⟨J,hJ,fun o t => ?_⟩
  exact StripCoordinates.block_coordinates (V := supplied R o t)
    (S := strips R (n+1) both) StripCoordinates.strips_supplied
    F.white.coords.toContinuousLinearEquiv vol

theorem other_swap {R : ℕ} (hw : 0 < width R (n+1)) (both : Bool) :
    let k := n+1
    let E := fun o t => otherSpace R k both o t
    let V := fun o t => otherVol R k both o t
    ∃ e : (E true both × E false true) ≃ᵐ (E both both × E (!both) true),
      (∀ H : ℝ, MeasurePreserving e
        ((V true both H).prod (V false true H)) ((V both both H).prod (V (!both) true H))) ∧
      ∀ x : supplySpace R true both, ∀ y : supplySpace R false true,
        let X := extendByZero (supplied R true both) x
        let Y := extendByZero (supplied R false true) y
        e (otherRead R k both true both x,otherRead R k both false true y) =
          (restrict (supplied R both both \ strips R k both) (exchange R k both X Y),
           restrict (supplied R (!both) true \ strips R k both) (exchange R k both Y X)) := by
  intro k E V
  obtain ⟨f,read⟩ := StripCoordinates.complement_labels hw both
  refine ⟨StripCoordinates.permute f,StripCoordinates.permute_volume f,?_⟩
  intro x y X Y
  rw [StripCoordinates.permute_apply]
  exact read X Y

end Orient.Swap.Str
