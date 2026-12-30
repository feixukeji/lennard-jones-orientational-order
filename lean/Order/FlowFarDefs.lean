import Order.FlowChannel
import Order.FlowLocal

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Flow
open Concrete Swap.Jet Thin

def outer (r : Run) (j : ℕ) (p : Period) (z : Plane) {k : ℕ} (x : Args k) (i : Fin k) :=
  nearRadius r.a j < sepDist p (x i) z

def vertex {k : ℕ} (I F B : Finset (Fin k)) := I \ (F \ B)

def coeffAt (r : Run) (j : ℕ) (p : Period) (t : ℝ) {k : ℕ} (x : Args k)
    (σ : Fin k → Bits) (i : Index) (z : Plane) (A : Cloud) (I : Finset (Fin k)) (y : Args k) :=
  let Y := sites p σ x I
  if fits r j Y i then
    r.coeff j p z t (Y \ i.1) i.1 i.2 A (SectorPartials.record p x y)
  else 0

end Orient.Evo.Flow
