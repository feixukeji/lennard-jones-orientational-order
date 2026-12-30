import Order.JointLists

noncomputable section
open LJ Finset Real
namespace Orient.Vib.Mod
open Concrete FinVol

theorem sum_directions {a : Params} {M : ℕ} {K : ℝ} (hr : 0 ≤ listRadius a) (hk : 0 ≤ K)
    (v : Field M) (h : ℝ) (F : ℕ → Sites M → ℝ)
    (bound : ∀ k ∈ levels a M, ∀ i, ∃ d ∈ insert 0 (offsets (listRadius a*2^k)),
      |F k i| ≤ K*(3/32:ℝ)^k*(((2:ℝ)^k)^2*h^2 + ‖relative i v d‖^2)) :
    |∑ k ∈ levels a M, ∑ i, F k i| ≤
      5*K*(1+pathCost (listRadius a))*(sites M*h^2+edges v) := by
  have hp : 0 ≤ pathCost (listRadius a) := by unfold pathCost; positivity
  have hs : 0 ≤ sites M := sq_nonneg _
  have he := edges_nn v
  have count : (Fintype.card (Sites M) : ℝ) = sites M := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, sites, pow_two]
  have level (k : ℕ) (mem : k ∈ levels a M) :
      |∑ i, F k i| ≤ (3/4 : ℝ)^k * (K * (sites M*h^2 + pathCost (listRadius a)*edges v)) := by
    choose d hd p using bound k mem
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => p i).trans ?_)
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, count]
    have t : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
    have spacing : sites M * (((2 : ℝ)^k)^2 * h^2) ≤ sites M * (((2 : ℝ)^k)^3 * h^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ t (by decide : 2 ≤ 3)) (sq_nonneg h)) hs
    have paths := list_paths hr t v d hd
    refine (mul_le_mul_of_nonneg_left (add_le_add spacing paths) (by positivity)).trans_eq ?_
    rw [pow_right_comm (2 : ℝ) k 3, show (3/4 : ℝ) = 3/32*2^3 by norm_num, mul_pow]
    ring
  have total : ∑ k ∈ levels a M, (3/4 : ℝ)^k ≤ 5 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
      (Cpl.geometric (by norm_num) (by norm_num) _)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum level).trans ?_)
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right total (by positivity)).trans ?_
  rw [← mul_assoc, mul_assoc (5*K)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [he, mul_nonneg hp (mul_nonneg hs (sq_nonneg h))]

end Orient.Vib.Mod
