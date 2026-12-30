import Order.ActionKernel
import Orient.Evo.Rate

noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Flow
open Concrete Swap.Jet

abbrev Index := Cloud × Patch

def fits (r : Run) (j : ℕ) (X : Cloud) (i : Index) :=
  i.1 ⊆ X ∧ i.2 ∈ r.labels j (X \ i.1)

def indices (r : Run) (j : ℕ) (X : Cloud) : Finset Index :=
  X.powerset.biUnion fun D =>
    let _ := labels_finite r j (X \ D)
    ((Set.toFinite (r.labels j (X \ D))).toFinset.image fun f => (D,f))

def charge (r : Run) (j : ℕ) (p : Period) (t : ℝ) (z : Plane)
    (X : Cloud) (i : Index) (l : Swap.Word) (A : Cloud) :=
  if fits r j X i then
    let H := ActionMeasure.energy r p (r.flow j t)
    |Run.partials l (r.coeff j p z t (X \ i.1) i.1 i.2 A) id| *
      Real.exp (H ((X \ i.1) ∪ A) - H X)
  else 0

theorem mem_indices {r : Run} {j : ℕ} {X : Cloud} {i : Index} :
    i ∈ indices r j X ↔ fits r j X i := by
  rcases i with ⟨D,f⟩
  simp [indices,fits]

end Orient.Evo.Flow
