import Order.FlowChannel
import Order.MixedIntegral
import Order.MixedExpProduct

noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Flow
open Concrete Swap.Jet Thin

def atCentre (r : Run) (j : ℕ) (p : Period) (t : ℝ) {k : ℕ} (x : Args k)
    (σ : Fin k → Bits) (l : List (Op k)) (z : Plane) :=
  ∑ i ∈ indices r j (sites p σ x Finset.univ),
    ∫ q, mixed l (term r j p t x σ i (z,q)) x Finset.univ
      ∂reference (r.a.topBit j+1) p.domain

end Orient.Evo.Flow
