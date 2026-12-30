import Order.GraphForceSum
import Order.WallDirection
import Order.ReadOnTorus
import Order.ChartIncrement

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ}
    (G : Net b p y l q) {m : ℕ} {D : Finset Lattice}

def outerPairs (l r : ℝ) (n : ℕ) := offsets (2^n/(2*l)) \ offsets r

def outerLists (r : ℝ) (n : ℕ) := (range (n+1)).filter fun k => r ≤ (2:ℝ)^k

def outerForce (a : Params) (U : Correction) (R r : ℝ) (n k : ℕ)
    (I : Finset (TestIndex b m)) (z w : InputVec b) :=
  G.tailDrive a U k (outerPairs l r n) R (outerLists r n) (I \ nearTests I r) z w

def outerEnergy (a : Params) (U : Correction) (R r : ℝ) (n k : ℕ)
    (I : Finset (TestIndex b m)) (z : InputVec b) :=
  (∑ v ∈ outerPairs l r n, (∑ i ∈ G.pairRoots R v, G.pairTerm a i v z)/12) +
    (∑ j ∈ outerLists r n, G.groupAt a U j z) + ∑ i ∈ I \ nearTests I r, G.fee a k i z

def outerValues {N : ℕ} (a : Params) (U : Correction) (R r : ℝ) (n k : ℕ)
    (I : Finset (TestIndex b m)) (D : Finset Lattice) (f : Lattice → Fin N)
    (E : Vec (N*2) →ₗᵢ[ℝ] InputVec b) (z : InputVec b) (i : Block.Index D) :=
  G.outerForce a U R r n k I z (E (Block.coord D f i))

lemma outer_large (l r : ℝ) (n : ℕ) (v : Lattice) (hv : v ∈ outerPairs l r n) :
    r ≤ ‖pt v‖ := by
  obtain ⟨h,out⟩ := mem_sdiff.mp hv
  exact le_of_not_gt fun lt => out ((offsets_iff _ _).mpr ⟨((offsets_iff _ _).mp h).1,lt.le⟩)

lemma outer_wall (I : Finset (TestIndex b m)) (r : ℝ) (i : TestIndex b m)
    (hi : i ∈ I \ nearTests I r) : r ≤ (2:ℝ)^i.2.1.val :=
  le_of_not_gt fun lt => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,lt⟩)

end Orient.Vib.Pinned.Net
