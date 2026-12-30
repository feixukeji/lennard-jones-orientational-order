import Order.FlowBootstrapDefs
import Order.FlowTree

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Flow
open Thin

def sites (p : Period) {k : ℕ} (σ : Fin k → Bits) (x : Args k) (I : Finset (Fin k)) :=
  I.image fun i => (p.wrap (x i),σ i)

def positions {k : ℕ} (x : Args k) (l : List (Op k)) :=
  l.map fun o => x o.1

def legal {k : ℕ} (l : List (Op k)) :=
  ∀ i j : Fin l.length, i ≠ j → (l.get i).1 = (l.get j).1 → (l.get i).2 ≠ none

def face {k : ℕ} (p : Period) (σ : Fin k → Bits) (I : Finset (Fin k)) (A : Cloud)
    (V : Correction) : SectorFn k :=
  fun y B => V p (sites p σ y (I ∩ B) ∪ A)

end Orient.Evo.Flow
