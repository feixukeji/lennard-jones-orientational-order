import Order.FlowCharge
import Order.FlowExponentDefs
import Order.FlowIntegral

noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Flow
open Concrete Swap.Jet Thin

def termBound (r : Run) (j : ℕ) (p : Period) (t P : ℝ) :=
  ∀ z ∈ p.domain, ∀ k (x : Args k) (σ : Fin k → Bits), x ∈ SectorSpace.domain r p k →
    SectorSpace.coloured r j σ → ∀ l : List (Op k), legal l → 1 ≤ l.length → l.length ≤ 7 →
    ∀ i : Index, ∀ q : Sample (r.a.topBit j+1),
    let G := mixed l (term r j p t x σ i (z,q)) x Finset.univ
    let W := cover r j p t z x σ l i (cloud q)
    let T := price r j p z (positions x l)
    (l.length ≤ 6 → |G| ≤ P * W * T) ∧
    (l.length = 7 → ∀ S : ℝ, 0 ≤ S → periodOp r p (r.flow j t) 7 S →
      ∀ sign : ℝ, |sign| = 1 → sign * G ≤ P * W * (T + gap r j p t x σ l S sign))

end Orient.Evo.Flow
