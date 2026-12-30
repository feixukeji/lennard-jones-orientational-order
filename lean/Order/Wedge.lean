import Order.GraphMoments

/-! A family of paths with uniform mass on each transverse row.
Row j has j+1 vertices. The two transition probabilities from vertex
i are (j+1-i)/(j+2) and (i+1)/(j+2). The squared flow costs one
harmonic sum. -/
noncomputable section
open LJ Real Finset
namespace Orient.Vib.Wedge

def row (X : ℕ → ℕ → ℝ) (j : ℕ) := (∑ i ∈ range (j+1), X j i) / (j+1:ℝ)
def stepCost (X : ℕ → ℕ → ℝ) (j i : ℕ) :=
  (X (j+1) i-X j i)^2 + (X (j+1) (i+1)-X j i)^2
def wedge (n : ℕ) := (range n ×ˢ range (n+1)).filter fun w => w.2 ≤ w.1

lemma wedge_mem {i j n : ℕ} : (j,i) ∈ wedge n ↔ j < n ∧ i ≤ j := by
  simp only [wedge, mem_filter,mem_product,mem_range]
  omega

lemma rows (X : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ w ∈ wedge n, stepCost X w.1 w.2) =
      ∑ j ∈ range n, ∑ i ∈ range (j+1), stepCost X j i := by
  rw [wedge,sum_filter,sum_product]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_filter]
  have h := mem_range.mp hj
  rw [show (range (n+1)).filter (fun i => i ≤ j) = range (j+1) by
    ext i; simp only [mem_filter,mem_range]; omega]

lemma distribute (X : ℕ → ℝ) (j : ℕ) :
    (∑ i ∈ range (j+1), (((j:ℝ)+1-i)*X i + ((i:ℝ)+1)*X (i+1))) =
      ((j:ℝ)+1)*∑ i ∈ range (j+2), X i := by
  let Y (i : ℕ) := (i:ℝ)*X i
  have telescope := sum_range_sub Y (j+1)
  have eq (i : ℕ) : ((j:ℝ)+1-i)*X i + ((i:ℝ)+1)*X (i+1) =
      ((j:ℝ)+1)*X i + (Y (i+1)-Y i) := by simp only [Y,Nat.cast_succ]; ring
  simp_rw [eq]
  rw [sum_add_distrib,telescope,← mul_sum,show j+2 = j+1+1 from rfl,
    sum_range_succ X (j+1)]
  simp [Y,mul_add]

lemma row_bound (X : ℕ → ℕ → ℝ) (j : ℕ) :
    ((j:ℝ)+1)*(row X (j+1)-row X j)^2 ≤ ∑ i ∈ range (j+1), stepCost X j i := by
  let p (i : ℕ) := ((j:ℝ)+1-i)/(j+2:ℝ)
  let q (i : ℕ) := ((i:ℝ)+1)/(j+2:ℝ)
  let A (i : ℕ) := X (j+1) i-X j i
  let B (i : ℕ) := X (j+1) (i+1)-X j i
  let D (i : ℕ) := p i * A i + q i * B i
  have mass (i) : p i+q i = 1 := by unfold p q; field_simp; ring
  have bound (i) (hi : i ∈ range (j+1)) : D i ^ 2 ≤ stepCost X j i := by
    have ji : (i:ℝ) ≤ j := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    have hp : 0 ≤ p i := div_nonneg (by linarith) (by positivity)
    have hq : 0 ≤ q i := by unfold q; positivity
    change (p i*A i + q i*B i)^2 ≤ A i^2+B i^2
    have e : (p i*A i + q i*B i)^2 + p i*q i*(A i-B i)^2 =
        p i*A i^2+q i*B i^2 := by
      linear_combination (p i*A i^2+q i*B i^2)*mass i
    linarith only [e,mul_nonneg (mul_nonneg hp hq) (sq_nonneg (A i-B i)),
      mul_le_of_le_one_left (sq_nonneg (A i)) (by linarith [mass i] : p i ≤ 1),
      mul_le_of_le_one_left (sq_nonneg (B i)) (by linarith [mass i] : q i ≤ 1)]
  have diff (i) : D i = (((j:ℝ)+1-i)*X (j+1) i + ((i:ℝ)+1)*X (j+1) (i+1))/(j+2:ℝ)
      - X j i := by
    unfold D A B p q
    field_simp
    ring
  have eq : ∑ i ∈ range (j+1), D i = ((j:ℝ)+1)*(row X (j+1)-row X j) := by
    simp_rw [diff]
    rw [sum_sub_distrib,← sum_div,distribute,row,row,Nat.cast_succ,
      show (j:ℝ)+1+1 = j+2 by ring]
    field_simp
  have m := sq_sum_le_card_mul_sum_sq (s := range (j+1)) (f := D)
  rw [card_range,Nat.cast_succ,eq,mul_pow,pow_two ((j:ℝ)+1),mul_assoc] at m
  exact (le_of_mul_le_mul_left m (by positivity)).trans (sum_le_sum bound)

end Orient.Vib.Wedge
