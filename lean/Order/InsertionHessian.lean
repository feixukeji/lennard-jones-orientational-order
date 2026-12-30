import Order.PlaneInsert
import Order.ShiftQuadratic
import Order.TripleWeight

/-! A finite insertion at a time suffices for the annulus. Centering
the velocities at the inserted particle before summing the three-point
bounds avoids any symmetry assumption on the individual Hessian blocks. -/
noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def directCost (z v : Patch) (r : Lattice) (S : Finset Lattice) :=
  ∑ i ∈ S, sixth (z r) (z i)*‖v i-v r‖^2

lemma sixth_nn (x y : Plane) : 0 ≤ sixth x y := by unfold sixth; positivity

variable {η L δ M : ℝ} {z v : Patch} {U : Correction} {V S : Finset Lattice}
  {r : Lattice}

lemma directCost_mono (z v : Patch) (r : Lattice) (sub : S ⊆ V) :
    directCost z v r S ≤ directCost z v r V :=
  sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => mul_nonneg (sixth_nn ..) (sq_nonneg _)

private lemma triple_row (hd : 0 ≤ δ) {i : Lattice} (x : Lattice → ℝ)
    (h : ∀ j, x j ≤ 2000*sixth (z r) (z i)*(sixth (z r) (z j)+sixth (z i) (z j)))
    (a : ∑ j ∈ S, sixth (z r) (z j) ≤ M) (b : ∑ j ∈ S, sixth (z i) (z j) ≤ M) :
    (∑ j ∈ S, δ*x j) ≤ 4000*δ*M*sixth (z r) (z i) := by
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun j (_ : j ∈ S) => h j)) hd).trans ?_
  rw [← mul_sum,sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add a b)
    (mul_nonneg (by norm_num) (sixth_nn ..))) hd).trans_eq (by ring)

lemma insertion_form (reg : Regular η L U) (norm : PlaneNorm η U δ) (hd : 0 ≤ δ)
    (sep : Vib.Apart η z (insert r S)) (hr : r ∉ S)
    (row : ∀ i ∈ insert r S, ∑ j ∈ S, sixth (z i) (z j) ≤ M) (v : Patch) :
    |patchQuadratic U z v (insert r S)-patchQuadratic U z v S| ≤
      16000*δ*M*directCost z v r S := by
  have sub : Vib.Apart η z S := fun _ m _ n => sep _ (mem_insert_of_mem m) _ (mem_insert_of_mem n)
  let w := fun i => v i-v r
  let H (i : Lattice) d j b :=
    Vib.secondAt U z (insert r S) i d j b - Vib.secondAt U z S i d j b
  let B (i j : Lattice) := δ*Vib.markWeight ![z r,z i,z j]
  have bound : ∀ i ∈ S, ∀ j ∈ S, ∀ d b, |H i d j b| ≤ B i j :=
    fun _ mi _ mj => insert_entry norm sep hr mi mj
  have sum (F : Lattice → Lattice → ℝ)
      (step : ∀ i ∈ S, ∑ j ∈ S, F i j ≤ 4000*δ*M*sixth (z r) (z i)) :
      (∑ i ∈ S, ‖w i‖^2 * ∑ j ∈ S, F i j) ≤ 4000*δ*M*directCost z v r S := by
    rw [directCost,mul_sum]
    exact sum_le_sum fun i m =>
      (mul_le_mul_of_nonneg_left (step i m) (sq_nonneg _)).trans_eq (by unfold w; ring)
  have d := row _ (mem_insert_self r S)
  have a := sum B fun i mi => triple_row hd (fun j => Vib.markWeight ![z r,z i,z j])
    (fun j => (triple_weight _ _ _).1) d (row _ (mem_insert_of_mem mi))
  have b := sum (fun i j => B j i) fun i mi =>
    triple_row hd (fun j => Vib.markWeight ![z r,z j,z i])
      (fun j => (triple_weight _ _ _).2) d (row _ (mem_insert_of_mem mi))
  rw [shift_quadratic reg sep v (v r),shift_quadratic reg sub v (v r),
    insertion_quadratic _ _ _ hr (sub_self _)]
  exact (absolute_form w bound).trans
    ((mul_le_mul_of_nonneg_left (add_le_add a b) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

theorem plane_quadratic (reg : Regular η L U) (norm : PlaneNorm η U δ) (hd : 0 ≤ δ)
    (sep : Vib.Apart η z V) (hm : 0 ≤ M)
    (row : ∀ i ∈ V, ∑ j ∈ V, sixth (z i) (z j) ≤ M) (v : Patch) :
    |patchQuadratic U z v V| ≤ 16000*δ*M*∑ i ∈ V, directCost z v i V := by
  have aux (S : Finset Lattice) (sub : S ⊆ V) :
      |patchQuadratic U z v S| ≤ 16000*δ*M*∑ i ∈ S, directCost z v i V := by
    induction S using Finset.induction_on with
    | empty => simp [patchQuadratic]
    | @insert r S hr ih =>
      have smaller := (subset_insert r S).trans sub
      have s : Vib.Apart η z (insert r S) := fun _ m _ n => sep _ (sub m) _ (sub n)
      have b (i) (hi : i ∈ insert r S) : ∑ j ∈ S, sixth (z i) (z j) ≤ M :=
        (sum_le_sum_of_subset_of_nonneg smaller (fun _ _ _ => sixth_nn ..)).trans (row _ (sub hi))
      rw [sum_insert hr,mul_add]
      have tri := abs_sub_le (patchQuadratic U z v (insert r S)) (patchQuadratic U z v S) 0
      rw [sub_zero,sub_zero] at tri
      exact tri.trans (add_le_add ((insertion_form reg norm hd s hr b v).trans
        (mul_le_mul_of_nonneg_left (directCost_mono z v r smaller) (by positivity))) (ih smaller))
  exact aux _ (Subset.refl _)

end Orient.Swap.Str
