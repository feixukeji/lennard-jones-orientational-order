import Order.JetOrbit
import Order.TurnTests

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Evo.Volume
open Concrete

def handed (e : Plane ≃ᵢ Plane) (b : Bool) :=
  ∀ x y z, Local.cross (e y-e x) (e z-e x) =
    if b then -Local.cross (y-x) (z-x) else Local.cross (y-x) (z-x)

def axis (b : Bool) (u : Lattice) := if b then u.swap else u
def spoke (b : Bool) (i : Fin 6) := if b then 1-i else i

end Orient.Evo.Volume
