import Order.TileScale

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned

def fringeCost (A : ℝ) := 2*(1+16*(A+4))^2

lemma fringeCost_pos {A : ℝ} (ha : 1 ≤ A) : 0 < fringeCost A := by
  have := zero_lt_one.trans_le ha
  unfold fringeCost
  positivity

lemma fringe_bound {A d : ℝ} (ha : 1 ≤ A) (hd : 0 ≤ d) (n : ℕ) :
    (∑ k ∈ (range n).filter (fringeAt A d), (((16:ℝ)^k)^2)⁻¹) ≤
      fringeCost A * ((1+d)^2)⁻¹ := by
  let S := (range n).filter (fringeAt A d)
  have close {k j : ℕ} (hk : k ∈ S) (hj : j ∈ S) : j < k+2 := by
    by_contra! gap
    have lower : A*16^j ≤ d := (mem_filter.mp hj).2.1.resolve_left (by omega)
    apply (mem_filter.mp hk).2.2.not_ge
    calc
      (A+4)*16^(k+1) ≤ 16*A*16^(k+1) :=
        mul_le_mul_of_nonneg_right (by linarith only [ha]) (by positivity)
      _ = A*16^(k+2) := by rw [pow_succ (16:ℝ) (k+1)]; ring
      _ ≤ A*16^j := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) gap)
        (zero_le_one.trans ha)
      _ ≤ d := lower
  have count : S.card ≤ 2 := by
    refine (card_le_card_of_injOn (t := range 2) (fun k => k % 2)
      (fun k _ => mem_range.mpr (Nat.mod_lt k (by decide))) ?_).trans_eq (card_range 2)
    intro k hk j hj eq
    change k % 2 = j % 2 at eq
    have left := close hk hj
    have right := close hj hk
    omega
  have each (k) (hk : k ∈ S) :
      (((16:ℝ)^k)^2)⁻¹ ≤ (1+16*(A+4))^2 * ((1+d)^2)⁻¹ := by
    have one : (1:ℝ) ≤ 16^k := one_le_pow₀ (by norm_num)
    have upper : d < (A+4)*16^(k+1) := (mem_filter.mp hk).2.2
    have scale : 1+d ≤ (1+16*(A+4))*16^k :=
      (add_le_add one upper.le).trans_eq (by rw [pow_succ]; ring)
    rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) scale 2
  refine (sum_le_sum each).trans ?_
  rw [sum_const, nsmul_eq_mul, fringeCost, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast count) (sq_nonneg _)) (by positivity)

end Orient.Vib.Pinned
