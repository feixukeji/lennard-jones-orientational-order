import Order.StripWalls
import Order.MiddleTotals
import Order.SeamContext

/-! Fields and physical representatives on the output side. -/
noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def fitField (a : Params) (j : ℕ) (l : ℝ) (o t : Bool) (X : Patch) :=
  let V := supplied (a.R j) o t
  (∀ v ∉ V, X v = 0) ∧ (∀ v ∈ V, ‖X v‖ ≤ size a j) ∧
    ∀ v ∈ V, ∀ w ∈ V, ∀ b : Lattice, hex (w-v+(100*a.R j : ℕ) • b) = 1 →
      ‖X v-X w‖ ≤ √a.β*min (a.η/4) (l*a.τ/1000)

def outputSeam (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (o t : Bool)
    (D : Cloud) (X : Patch) : Seam :=
  let V := supplied (r.a.R j) o t
  let b := if t then q else p
  let Y := physical r.a j (r.spacing j) p ν X
  ⟨o,t,D,End.down b (End.sites Y V) ∪ End.down b D,X,V.card⟩

def middleStrict (a : Params) (j : ℕ) (X : Patch) :=
  ∀ v, midRoot (a.R j) v → ∀ k ≤ a.topBit j, ∀ z ∈ scaled a X v k, z < 1

lemma clear_middle_field {a : Params} {j : ℕ} {X : Patch} (rs : RefillScale a)
    (num : Numeric a) (hb : 0 < a.b)
    (pass : ∀ i, ‖argument a j i X‖ < 1) : middleStrict a j X := by
  let p : Period := ⟨1,0,one_pos⟩
  let ν : Channel := (0,∅,0)
  let e : Seam := ⟨false,false,∅,∅,X,0⟩
  have feas : MidFeasible (run a 0) j p ν e := by
    intro z hz
    change z ∈ middle a j p ν (common (a.R j) X) at hz
    rw [middle_list hb] at hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact ⟨norm_nonneg _,pass i⟩
  exact (middle_totals rs num feas).2

end Orient.Swap.Str
