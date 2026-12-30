import Order.DeepRing
import Order.IndexWalls
import Order.WallIndex
import Orient.Vib.Mod.Tail

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec
open Concrete Vib.Pinned

def ringSites (r : Run) (j : ℕ) (p : Period) (b : Record) (i : ℕ) (c : Plane) :=
  univ.filter fun u : Fin b.free =>
    8*step r j i ≤ sepDist p c (b.lift u) ∧ sepDist p c (b.lift u) ≤ 100000*step r j i

def ringIndices (r : Run) (j : ℕ) (p : Period) (b : Record) (i : ℕ) (c : Plane) :=
  univ.filter fun d : TestIndex b (r.a.topBit j) =>
    d.1 ∈ ringSites r j p b i c ∧ d.2.1.val ≤ r.a.topBit i

def contrastAt (r : Run) (j : ℕ) (p : Period) (b : Record)
    (d : TestIndex b (r.a.topBit j)) (x : b.Space) :=
  let k := d.2.1.val
  let Y := testSource r p b d.1 k
  √(2^k) * frob ((tests (2^k)).get d.2.2 (Code.moved p b x ∘ Y)) / r.a.b

def wallHit (r : Run) (j : ℕ) (p : Period) (b : Record) (i : ℕ) (c : Plane) : Set b.Space :=
  {x | ∃ d ∈ ringIndices r j p b i c, 1-2/(r.a.R i:ℝ) < contrastAt r j p b d x}

lemma ring_mem {r : Run} {j i : ℕ} {p : Period} {b : Record} {c : Plane}
    {d : TestIndex b (r.a.topBit j)} (m : d ∈ ringIndices r j p b i c) :
    b.lift d.1 ∈ band p (step r j i) c := by
  obtain ⟨lo,hi⟩ := (mem_filter.mp (mem_filter.mp m).2.1).2
  exact ⟨by linarith only [lo,hi],by linarith only [lo,hi]⟩

end Orient.Rec
