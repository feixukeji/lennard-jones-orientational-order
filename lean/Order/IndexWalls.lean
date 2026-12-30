import Order.MatchGraph

noncomputable section
open LJ Real Finset
open scoped ENNReal Classical
namespace Orient.Vib.Pinned
open Concrete

def testSource (r : Run) (p : Period) (b : Record) (i : Fin b.free) (k : ℕ) :=
  chart (support p (b.placed p b.lift)) (r.spacing (birth r.a k)) r.a.τ (p.wrap (b.lift i)) (2^k)

def testFee (r : Run) (j : ℕ) (p : Period) (b : Record)
    (d : TestIndex b (r.a.topBit j)) (x : b.Space) :=
  let k := d.2.1.val
  let Y := testSource r p b d.1 k
  wall (√(2^k) * frob ((tests (2^k)).get d.2.2 (Code.moved p b x ∘ Y)) / r.a.b)

theorem wall_catalogue (a : Params) (U : Correction) (j : ℕ) (p : Period)
    (b : Record) (y : b.Space) :
    let r := D.run a U
    let L := (D.book a U).walls r j p b y
    ∀ F : (b.Space → ℝ≥0∞) → ℕ,
      (L.map F).sum = ∑ d ∈ testsAt r j p b y, F (testFee r j p b d) := by
  intro r L F
  have flat {α : Type} (xs : List α) (g : α → List (b.Space → ℝ≥0∞)) :
      ((xs.flatMap g).map F).sum = (xs.map fun i => ((g i).map F).sum).sum := by
    rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    rfl
  have range_sum (n : ℕ) (f : ℕ → ℕ) :
      ((List.range n).map f).sum = ∑ k ∈ range n, f k := by
    rw [← List.map_coe_finRange_eq_range, List.map_map, ← Fin.sum_univ_def]
    exact Fin.sum_univ_eq_sum_range f n
  have indexed {α : Type} (xs : List α) (f : α → ℕ) :
      (xs.map f).sum = ∑ d : Fin xs.length, f (xs.get d) := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum ((congrArg (List.map f) (List.ofFn_get xs)).symm.trans List.map_ofFn)
  unfold L Book.walls testsAt
  rw [flat, ← Fin.sum_univ_def, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [flat, range_sum, ← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : deep r j p b y i k.val
  · simp only [ite_eq_left h, D, Code.book, List.map_map, indexed]
    rfl
  simp only [ite_eq_right h, List.map_nil, List.sum_nil, sum_const_zero]

end Orient.Vib.Pinned
