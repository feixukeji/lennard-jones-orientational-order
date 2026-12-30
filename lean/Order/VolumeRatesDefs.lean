import Order.VolumePlacement
import Order.VolumeSelection

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Volume
open Concrete Swap.End

def matchingRates (r : Run) (j : ℕ) :=
  ∀ p q : Period, r.a.radius j ≤ p.L → r.a.radius j ≤ q.L →
    ∀ (e : Plane ≃ᵢ Plane) (b : Bool), handed e b → ∀ z : Plane, ∀ C D A : Cloud,
    room p z (C ∪ D ∪ A) → room q z (C ∪ D ∪ A) →
    ∀ f ∈ labels r.a j C, ∀ t : ℝ,
      r.coeff j p (p.fold z) t (down p C) (down p D) (repLabel r.a j p f) (down p A) id =
      r.coeff j q (q.fold (e z)) t (down q (act e C)) (down q (act e D))
        (repLabel r.a j q (twist r.a j e b f)) (down q (act e A)) id

end Orient.Evo.Volume
