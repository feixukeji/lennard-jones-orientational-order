import Order.BlockBands
import Order.BlockBox

noncomputable section
open LJ Real Finset
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Block
open Concrete FinVol Cpl

variable {M N d e : ℕ}

open Swap.Str

lemma part_gradient {j : ℕ} (hj : j+1 ≤ rootLevel M) (P : Patch) :
    let S := square (patchSize M)
    mass₂ S (part M P (j+1)) ≤ 4*(blockSize M j : ℝ)^2 * gradient S P := by
  intro S
  have div : blockSize M (j+1) ∣ blockSize M j := by
    rw [scale_step hj]
    exact dvd_mul_left _ _
  have split := power_split (scale_pos _ _) (scale_pos _ _) div (scale_div M j) P
  have fine := projection_energy (scale_pos _ _) (scale_div M (j+1)) P
  have coarse := projection_energy (scale_pos _ _) (scale_div M j) P
  have nn : 0 ≤ mass₂ S (P - proj (blockSize M (j+1)) P) := sum_nonneg fun _ _ => sq_nonneg _
  rw [part]
  refine le_trans ?_ (total_bound (scale_pos _ _) (scale_div M j) P)
  unfold S at nn ⊢
  linarith only [split, fine, coarse, nn]

private lemma normalize_cost {a b n E : ℝ} (hn : 0 < n) (hb : 0 < b)
    (bound : a*b ≤ 65536*E*n^2) : a/n^2 ≤ 65536*(1/b)*E := by
  rwa [mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hb]

theorem square_cost (hm : 16 ≤ M) {m : ℝ} (h : 1 ≤ m*M)
    {j : ℕ} (hj : j ≤ rootLevel M) (P : Patch) :
    let S := square (patchSize M)
    Swap.Str.mass₂ S (part M P j) / (patchSize M:ℝ)^2 ≤
      65536 * FinVol.cost (2^j) (Cpl.factor M m) *
        (Swap.Str.gradient S P + weight M m * Swap.Str.mass₂ S P) := by
  intro S
  let E := gradient S P + weight M m * mass₂ S P
  have hn : 0 < (patchSize M : ℝ) := Nat.cast_pos.mpr (size_pos M)
  have hp : 0 < (M:ℝ) := Nat.cast_pos.mpr (by omega)
  have hg : 0 ≤ gradient S P := sum_nonneg fun _ _ => sq_nonneg _
  have nn (T : Patch) : 0 ≤ mass₂ S T := sum_nonneg fun _ _ => sq_nonneg _
  have hw := weight_pos hp m
  have ge : gradient S P ≤ E := le_add_of_nonneg_right (mul_nonneg hw.le (nn P))
  have ep : 0 ≤ E := hg.trans ge
  have size : (M:ℝ)^2 ≤ 65536*(patchSize M:ℝ)^2 := by
    have le : (M:ℝ) ≤ 256*patchSize M := by exact_mod_cast (scale_bounds hm).2.1
    exact (pow_le_pow_left₀ hp.le le 2).trans_eq (by ring)
  have scale : (Cpl.factor M m)^4 = weight M m * (M:ℝ)^2 := by
    rw [Cpl.factor, Cpl.weight, max_eq_right h, show (4:ℕ) = 2*2 by rfl, pow_mul,
      Real.sq_sqrt (zero_le_one.trans h), div_mul_cancel₀ _ (by positivity)]
  have mass : mass₂ S (part M P j) ≤ mass₂ S P :=
    (single_le_sum (f := fun i => mass₂ S (part M P i)) (fun i _ => nn _)
      (mem_range.mpr (Nat.lt_succ_of_le hj))).trans_eq (parseval P M)
  have weighted : mass₂ S (part M P j) * (Cpl.factor M m)^4 ≤
      65536*E*(patchSize M:ℝ)^2 := by
    have le : weight M m * mass₂ S (part M P j) ≤ E :=
      (mul_le_mul_of_nonneg_left mass hw.le).trans (le_add_of_nonneg_left hg)
    rw [scale, ← mul_assoc, mul_comm (mass₂ S _)]
    exact (mul_le_mul le size (sq_nonneg _) ep).trans_eq (by ring)
  rw [FinVol.cost, mul_min_of_nonneg _ _ (by norm_num), min_mul_of_nonneg _ _ ep]
  have hf := factor_ge M m
  have fp := zero_lt_one.trans_le hf
  refine le_min (normalize_cost hn (by positivity) ?_) (normalize_cost hn (by positivity) weighted)
  cases j with
  | zero =>
    rw [pow_zero, one_pow, mul_one]
    exact (le_mul_of_one_le_right (nn _) (one_le_pow₀ hf)).trans weighted
  | succ j =>
    have eq := ((scale_bounds hm).2.2 j (by omega)).2
    have ratio : 4*(blockSize M j:ℝ)^2 * ((2:ℝ)^(j+1))^8 = 1024*(patchSize M:ℝ)^2 := by
      rw [← eq, pow_succ]
      ring
    refine (mul_le_mul_of_nonneg_right (part_gradient hj P) (by positivity)).trans ?_
    rw [mul_right_comm, ratio, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) ge hg (by norm_num)) (sq_nonneg _)

end Orient.Vib.Block
