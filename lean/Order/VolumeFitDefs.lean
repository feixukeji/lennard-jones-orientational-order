import Order.VolumeStarDefs
import Order.OldTestJets
import Order.ProperPolar

noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Evo.Volume
open Concrete

def fitMatch (a : Params) (j : ℕ) (p q : Period) (ν μ : Channel)
    (e : Plane ≃ᵢ Plane) (b : Bool) :=
  μ.1 = e ν.1 ∧ ∀ i ∈ band a j,
    liftAt q μ.1 (μ.2.2 (axis b i)) = e (liftAt p ν.1 (ν.2.2 i))

end Orient.Evo.Volume
