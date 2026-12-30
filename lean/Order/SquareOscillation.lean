import Order.SquareDomain

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Rec
open Concrete

private lemma line_le_full (I : Finset ℤ) (u : ℤ → Plane) :
    Swap.Str.line I u ≤ ∑ i ∈ I, ‖u (i+1)-u i‖^2 :=
  sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => sq_nonneg _

-- As in Swap.Str.path_sum, take the path through (y.1,x.2), keeping
-- separate bounds on the two axes so that no diagonal edges are needed.
private lemma axis_path_sum {I J : Finset ℤ} (a : Swap.Str.Interval I)
    (b : Swap.Str.Interval J) (P : Patch) {E : ℝ}
    (rows : ∑ j ∈ J, Swap.Str.line I (fun i => P (i,j)) ≤ E)
    (cols : ∑ i ∈ I, Swap.Str.line J (fun j => P (i,j)) ≤ E) :
    let D := I ×ˢ J
    ∑ x ∈ D, ∑ y ∈ D, ‖P x-P y‖^2 ≤
      (D.card:ℝ) * (2*((I.card:ℝ)^2+(J.card:ℝ)^2)*E) := by
  intro D
  let r (x : Lattice) := 2*I.card*Swap.Str.line I (fun i => P (i,x.2))
  let s (y : Lattice) := 2*J.card*Swap.Str.line J (fun j => P (y.1,j))
  have step (x) (hx : x ∈ D) (y) (hy : y ∈ D) : ‖P x-P y‖^2 ≤ r x + s y := by
    obtain ⟨xi,xj⟩ := mem_product.mp hx
    obtain ⟨yi,yj⟩ := mem_product.mp hy
    have f := Swap.Str.along a yi xi (fun i => P (i,x.2))
    have g := Swap.Str.along b yj xj (fun j => P (y.1,j))
    refine (Swap.Str.tri_sq _ (P (y.1,x.2)) _).trans ?_
    unfold r s
    rw [mul_assoc,mul_assoc (2:ℝ) (J.card:ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_left f (by norm_num))
      (mul_le_mul_of_nonneg_left g (by norm_num))
  have h : (∑ x ∈ D, r x) ≤ 2*(I.card:ℝ)^2*E := by
    rw [show D = I ×ˢ J from rfl,sum_product_right]
    simp only [r,sum_const,nsmul_eq_mul,← mul_sum]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left rows (by positivity))
  have k : (∑ y ∈ D, s y) ≤ 2*(J.card:ℝ)^2*E := by
    rw [show D = I ×ˢ J from rfl,sum_product]
    simp only [s,sum_const,nsmul_eq_mul,← mul_sum]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left cols (by positivity))
  refine (sum_le_sum fun x hx => sum_le_sum (step x hx)).trans ?_
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ((add_le_add h k).trans_eq (by ring)) (by positivity)

theorem square_oscillation {n : ℕ} (hn : 1 ≤ n) (v : Lattice) (P : Patch) :
    ∑ x ∈ gridBox v n, ‖P x - mean (gridBox v n) P‖^2 ≤
      36*(n:ℝ)^2*gridEnergy P v n := by
  let side (i : ℤ) := Icc (i-n) (i+n)
  have interval (i : ℤ) : Swap.Str.Interval (side i) := by
    intro a ha b hb k lo hi
    exact mem_Icc.mpr ⟨(mem_Icc.mp ha).1.trans lo, hi.trans (mem_Icc.mp hb).2⟩
  have length (i : ℤ) : ((side i).card:ℝ) = 2*(n:ℝ)+1 := by
    have h : (side i).card = 2*n+1 := by
      unfold side
      rw [Int.card_Icc]
      omega
    exact_mod_cast h
  have rows : ∑ j ∈ side v.2, Swap.Str.line (side v.1) (fun i => P (i,j)) ≤
      gridEnergy P v n := by
    rw [grid_sum,gridBox,sum_product_right]
    simp only [Prod.mk_add_mk,add_zero]
    refine sum_le_sum fun j _ => (line_le_full (side v.1) (fun i => P (i,j))).trans ?_
    exact sum_le_sum fun i _ => le_add_of_nonneg_right (sq_nonneg _)
  have cols : ∑ i ∈ side v.1, Swap.Str.line (side v.2) (fun j => P (i,j)) ≤
      gridEnergy P v n := by
    rw [grid_sum,gridBox,sum_product]
    simp only [Prod.mk_add_mk,add_zero]
    refine sum_le_sum fun i _ => (line_le_full (side v.2) (fun j => P (i,j))).trans ?_
    exact sum_le_sum fun j _ => le_add_of_nonneg_left (sq_nonneg _)
  have pos : 0 < ((gridBox v n).card:ℝ) := by rw [grid_card]; positivity
  have bound := le_of_mul_le_mul_left ((Swap.Str.scatter (gridBox v n) P).trans
    (axis_path_sum (interval v.1) (interval v.2) P rows cols)) pos
  simp only [length] at bound
  have nn : 0 ≤ gridEnergy P v n := by
    rw [grid_sum]
    exact sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine bound.trans (mul_le_mul_of_nonneg_right ?_ nn)
  have size : 2*(n:ℝ)+1 ≤ 3*n := by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  linarith only [pow_le_pow_left₀ (by positivity) size 2]

end Orient.Rec
