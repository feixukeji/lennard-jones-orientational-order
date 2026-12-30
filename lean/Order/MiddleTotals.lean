import Order.MiddleIndex
import Orient.Swap.Str.Smooth

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def rootW (a : Params) (j : ℕ) (x : Patch) (v : Lattice) :=
  ∑ k ∈ range (a.topBit j+1), ((scaled a x v k).map (fun z => (wall z).toReal)).sum

theorem middle_totals {a : Params} {U : Correction} {j : ℕ} {p : Period} {ν : Channel}
    {e : Seam} (rs : RefillScale a) (n : Numeric a)
    (feas : MidFeasible (run a U) j p ν e) :
    barriers (run a U) j p ν e.field =
      ∑ v ∈ midSet (a.R j), rootW a j e.field v ∧
    ∀ v, midRoot (a.R j) v → ∀ k ≤ a.topBit j, ∀ z ∈ scaled a e.field v k, z < 1 := by
  let rows := fun v => (List.range (a.topBit j+1)).flatMap (scaled a e.field v)
  have unmask : middle a j p ν (annField (a.R j) e.field) =
      (midSet (a.R j)).toList.flatMap rows := by
    refine List.flatMap_congr fun v hv => List.flatMap_congr fun k hk => ?_
    have root : midRoot (a.R j) v := (mem_filter.mp (mem_toList.mp hv)).2
    exact mid_mask root (Swap.test_size rs n (Nat.le_of_lt_succ (List.mem_range.mp hk)))
  constructor
  · let cost := fun z : ℝ => (wall z).toReal
    have flat {α : Type} (xs : List α) (g : α → List ℝ) :
        ((xs.flatMap g).map cost).sum = (xs.map fun i => ((g i).map cost).sum).sum := by
      rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
      rfl
    change ((middle a j p ν (annField (a.R j) e.field)).map cost).sum = _
    rw [unmask, flat, Finset.sum_map_toList]
    refine sum_congr rfl fun v _ => ?_
    unfold rows
    rw [flat, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    rfl
  intro v root k hk z hz
  have hv : v ∈ midSet (a.R j) := by
    refine mem_filter.mpr ⟨?_, root⟩
    have hi := root.2
    simp only [Concrete.box, mem_product, mem_Icc, rad] at hi ⊢
    omega
  refine (feas z ?_).2
  change z ∈ middle a j p ν (annField (a.R j) e.field)
  rw [unmask]
  exact List.mem_flatMap.mpr ⟨v, mem_toList.mpr hv, List.mem_flatMap.mpr
    ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), hz⟩⟩

end Orient.Swap.Str
