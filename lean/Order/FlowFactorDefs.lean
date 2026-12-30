import Order.FlowFar
import Order.FlowExponentDefs
import Order.FlowCharge

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Flow
open Concrete Swap.Jet Thin

def cutTerm (r : Run) (j : ℕ) (p : Period) (t : ℝ) {k : ℕ} (x : Args k)
    (σ : Fin k → Bits) (i : Index) (a : ChangeSample r j) (I F : Finset (Fin k)) : SectorFn k :=
  fun y B => term r j p t x σ i a y (vertex I F B)

end Orient.Evo.Flow
