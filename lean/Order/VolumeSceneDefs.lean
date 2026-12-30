import Order.VolumeStar
import Order.RateSums
import Order.FlowNorm

/-! Comparison in common plane coordinates. Centres are central
representatives, while positions in the two views are unwrapped. -/
noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Evo.Volume
open Concrete Swap.End

def Placed (p : Period) (z : Plane) (X : Cloud) :=
  z ∈ p.domain ∧ ∀ x ∈ X, ‖x.1-z‖ ≤ 3*p.L/10

def view (a : Params) (j : ℕ) (p : Period) (z : Plane) (C : Cloud) (f : Patch) : Channel :=
  (z,down p C,repLabel a j p f)

def twist (a : Params) (j : ℕ) (e : Plane ≃ᵢ Plane) (b : Bool) (f : Patch) : Patch :=
  fun v => if v ∈ band a j then e (f (axis b v)) else 0

def patchImage (R : ℕ) (o : Bool) (e : Plane ≃ᵢ Plane) (b : Bool) (X : Patch) : Patch :=
  fun v => if v ∈ extend (patch R o) then e (X (axis b v)) else X v

end Orient.Evo.Volume
