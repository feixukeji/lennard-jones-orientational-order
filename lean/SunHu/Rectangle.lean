import SunHu.Scales

/-! Appendix B. The unnormalized discrete L⁴ inequality, including
non-square rectangles and both boundary rows. -/
open Finset Real
noncomputable section
namespace SunHu.Rectangle

def mass (n : ℕ) (z : ℕ → ℝ) := ∑ i ∈ range (n+1), z i ^ 2
def grad (n : ℕ) (z : ℕ → ℝ) := ∑ i ∈ range n, (z (i+1)-z i)^2
def variation (n : ℕ) (z : ℕ → ℝ) := ∑ i ∈ range n, |z (i+1)^2-z i^2|
def cap (n : ℕ) (z : ℕ → ℝ) := mass n z/(n+1) + variation n z

theorem point {i n : ℕ} (hi : i ≤ n) (z : ℕ → ℝ) : z i^2 ≤ cap n z := by
  have aux (k l : ℕ) (h : k ≤ l) (hl : l ≤ n) :
      |z l^2-z k^2| ≤ variation n z := by
    rw [←sum_Ico_sub (fun i => z i ^ 2) h]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum_of_subset_of_nonneg (fun i m => mem_range.mpr
      ((mem_Ico.mp m).2.trans_le hl)) (fun _ _ _ => abs_nonneg _)
  have e (j) (hj : j ∈ range (n+1)) : z i^2 - variation n z ≤ z j^2 := by
    rcases le_total i j with a|a
    · linarith [(abs_le.mp (aux i j a (Nat.le_of_lt_succ (mem_range.mp hj)))).1]
    · linarith [(abs_le.mp (aux j i a hi)).2]
  unfold cap mass
  rw [←sub_le_iff_le_add,le_div_iff₀ (by positivity),mul_comm]
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using sum_le_sum e

theorem var_bound (n : ℕ) (z : ℕ → ℝ) :
    variation n z ≤ 2 * √(mass n z) * √(grad n z) := by
  let a i := |z (i+1)+z i|
  let b i := |z (i+1)-z i|
  have f : ∑ i ∈ range n, a i^2 ≤ 4*mass n z := by
    have k (i) (_ : i ∈ range n) : a i^2 ≤ 2*z (i+1)^2+2*z i^2 := by
      unfold a
      rw [sq_abs]
      linarith [sq_nonneg (z (i+1)-z i)]
    apply (sum_le_sum k).trans
    rw [sum_add_distrib,←mul_sum,←mul_sum]
    have c : (∑ i ∈ range n, z (i+1)^2) + z 0^2 = mass n z := (sum_range_succ' (fun i => z i^2) n).symm
    have d : (∑ i ∈ range n, z i^2) + z n^2 = mass n z := (sum_range_succ (fun i => z i^2) n).symm
    linarith [sq_nonneg (z 0),sq_nonneg (z n)]
  have g : ∑ i ∈ range n, b i^2 = grad n z := by simp [b,grad]
  have e (i) : |z (i+1)^2-z i^2| = a i*b i := by rw [sq_sub_sq,abs_mul]
  unfold variation
  simp_rw [e]
  apply (sum_mul_le_sqrt_mul_sqrt _ a b).trans
  rw [g]
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  apply (sqrt_le_sqrt f).trans
  rw [Real.sqrt_mul (by norm_num)]
  norm_num

def rows (m n : ℕ) (z : ℕ → ℕ → ℝ) := ∑ i ∈ range (m+1), mass n (z i)
def edges (m n : ℕ) (z : ℕ → ℕ → ℝ) := ∑ i ∈ range (m+1), grad n (z i)
def flip (z : ℕ → ℕ → ℝ) := fun j i => z i j

theorem cap_sum (m n : ℕ) (z : ℕ → ℕ → ℝ) :
    ∑ i ∈ range (m+1), cap n (z i) ≤ rows m n z/(n+1) +
      2*√(rows m n z)*√(edges m n z) := by
  simp only [cap,sum_add_distrib,←sum_div,rows,edges]
  apply add_le_add_right
  apply (sum_le_sum (fun i _ => var_bound n (z i))).trans
  simp only [mul_assoc,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (sum_mul_le_sqrt_mul_sqrt _ (fun i => √(mass n (z i)))
      (fun i => √(grad n (z i)))).trans
  simp only [show ∀ i, √(mass n (z i))^2 = mass n (z i) from fun _ =>
      Real.sq_sqrt (by unfold mass; positivity),
    show ∀ i, √(grad n (z i))^2 = grad n (z i) from fun _ =>
      Real.sq_sqrt (by unfold grad; positivity),le_refl]




theorem fourth (m n : ℕ) (z : ℕ → ℕ → ℝ) :
    ∑ i ∈ range (m+1), ∑ j ∈ range (n+1), z i j^4 ≤
    (rows m n z/(n+1)+2*√(rows m n z)*√(edges m n z)) *
    (rows m n z/(m+1)+2*√(rows m n z)*√(edges n m (flip z))) := by
  have h (i) (hi : i ∈ range (m+1)) (j) (hj : j ∈ range (n+1)) :
      z i j^4 ≤ cap n (z i) * cap m (flip z j) := by
    have a := point (Nat.le_of_lt_succ (mem_range.mp hj)) (z i)
    have b := point (Nat.le_of_lt_succ (mem_range.mp hi)) (flip z j)
    rw [show (4:ℕ) = 2*2 by rfl,pow_mul,sq]
    exact mul_le_mul a b (sq_nonneg _) ((sq_nonneg _).trans a)
  apply (sum_le_sum (fun i hi => sum_le_sum (h i hi))).trans
  simp only [←mul_sum,←sum_mul]
  have b := cap_sum n m (flip z)
  have r : rows n m (flip z) = rows m n z := by unfold rows mass flip; rw [sum_comm]
  rw [r] at b
  have nn (i j : ℕ) (v : ℕ → ℕ → ℝ) : 0 ≤ ∑ k ∈ range (i+1), cap j (v k) := by
    apply sum_nonneg
    intro k _
    unfold cap mass variation
    positivity
  exact mul_le_mul (cap_sum m n z) b (nn _ _ _) ((nn _ _ _).trans (cap_sum m n z))

end SunHu.Rectangle

