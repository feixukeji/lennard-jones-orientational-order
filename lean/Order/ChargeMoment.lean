import Order.ForceData

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Mod

private lemma geometric_subset (S : Finset ℕ) {r : ℝ} (hr : 0 ≤ r) (lt : r < 1) :
    (∑ k ∈ S, r^k) ≤ (1-r)⁻¹ :=
  ((summable_geometric_of_lt_one hr lt).sum_le_tsum S (fun k _ => pow_nonneg hr k)).trans_eq
    (tsum_geometric_of_lt_one hr lt)

private lemma weighted_max (S : Finset ℕ) (G : ℕ → ℝ) (pos : ∀ k ∈ S, 0 ≤ G k) :
    (∑ k ∈ S, (49/50:ℝ)^k * G k)^26 ≤ 50^26 * ∑ k ∈ S, (G k)^26 := by
  rcases S.eq_empty_or_nonempty with e | ne
  · simp [e]
  obtain ⟨i,hi,largest⟩ := S.exists_max_image G ne
  have weights : (∑ k ∈ S, (49/50:ℝ)^k) ≤ 50 :=
    (geometric_subset S (by norm_num) (by norm_num)).trans_eq (by norm_num)
  have h : (∑ k ∈ S, (49/50:ℝ)^k * G k) ≤ 50 * G i := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right weights (pos i hi))
    rw [sum_mul]
    exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (largest k hk) (by positivity)
  refine (pow_le_pow_left₀ (sum_nonneg fun k hk => mul_nonneg (by positivity) (pos k hk))
    h 26).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun k => (G k)^26) (fun k hk => pow_nonneg (pos k hk) _) hi)
    (by positivity)

theorem charge_moment {N : ℕ} {B : ℝ} (hb : 0 < B)
    (S : Finset ℕ) (F : ℕ → Fin N → ℝ) (pos : ∀ k ∈ S, ∀ j, 0 ≤ F k j)
    (total : ∀ k ∈ S, ∑ j, F k j ≤ B*N)
    (point : ∀ k ∈ S, ∀ j, F k j ≤ B*4^k) :
    (∑ j, (∑ k ∈ S, (16/63:ℝ)^k * F k j)^26) ≤ (100*B)^26*N := by
  let q : ℝ := (16/63)/(49/50)
  have hq : 0 ≤ q := by unfold q; positivity
  have ratio : q^26 * 4^25 ≤ (3/4:ℝ) := by unfold q; norm_num
  have each (j : Fin N) : (∑ k ∈ S, (16/63:ℝ)^k * F k j)^26 ≤
      50^26 * ∑ k ∈ S, (q^k * F k j)^26 := by
    have split : (16/63:ℝ) = 49/50*q := by unfold q; norm_num
    simp only [split,mul_pow (49/50:ℝ) q,mul_assoc]
    exact weighted_max S (fun k => q^k * F k j)
      (fun k hk => mul_nonneg (pow_nonneg hq _) (pos k hk j))
  -- Use the pointwise bound on 25 factors and sum the remaining factor over sites.
  have layer (k) (hk : k ∈ S) :
      (∑ j, (q^k * F k j)^26) ≤ (3/4:ℝ)^k * (B^26*N) := by
    have bound (j) : (q^k * F k j)^26 ≤ (q^k)^26 * (B*4^k)^25 * F k j := by
      rw [mul_pow,show (F k j)^26 = (F k j)^25 * F k j from pow_succ _ 25,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (pos k hk j) (point k hk j) 25) (by positivity)) (pos k hk j)
    refine (sum_le_sum (s := univ) (fun j _ => bound j)).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (total k hk) (by positivity)).trans ?_
    calc
      _ = (q^26 * 4^25)^k * (B^26*N) := by
        rw [pow_right_comm q k 26,mul_pow B,pow_right_comm (4:ℝ) k 25,mul_pow (q^26)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ratio k)
        (by positivity)
  have tail : (∑ k ∈ S, (3/4:ℝ)^k) ≤ 4 :=
    (geometric_subset S (by norm_num) (by norm_num)).trans_eq (by norm_num)
  refine (sum_le_sum (s := univ) (fun j _ => each j)).trans ?_
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum layer) (by positivity : (0:ℝ) ≤ 50^26)).trans ?_
  rw [← sum_mul,← mul_assoc,mul_pow (100:ℝ),mul_assoc ((100:ℝ)^26)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left tail (by positivity : (0:ℝ) ≤ 50^26)).trans (by norm_num))
    (by positivity)

end Orient.Vib.Mod
