import Orient.Swap.Str.Selection
import Orient.Vib.Mod.Tail

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def siteLabel {M : ℕ} (i : Vib.Sites M) : Lattice :=
  ((i.1.val:ℤ)-↑(M/2),(i.2.val:ℤ)-↑(M/2))

def colWeight {M k : ℕ} (v : Lattice) (i : Vib.Mod.Idx M k) :=
  let s := 2^i.2.1.val
  if rad (siteLabel i.1-v) ≤ 5*s then ((s:ℝ)^4)⁻¹ else 0

def colFactor {M k : ℕ} (i : Vib.Mod.Idx M k) := ((2:ℝ)^i.2.1.val)^10

private lemma col_scales (k : ℕ) :
    (∑ d : (Σ j : Fin (k+1), Vib.Mod.Test j.val), ((2:ℝ)^d.1.val)⁻¹) ≤ 120 := by
  have half : (∑ j ∈ range (k+1), (1/2:ℝ)^j) ≤ 2 := by
    linarith only [geom_sum_mul_neg (1/2:ℝ) (k+1),pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (k+1)]
  rw [← Fin.sum_univ_eq_sum_range] at half
  simp only [one_div,inv_pow] at half
  rw [Fintype.sum_sigma]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left half (by norm_num : (0:ℝ) ≤ 60)).trans_eq
    (by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  dsimp only
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Vib.Mod.test_count j.val) (by positivity)

private lemma col_level (M j : ℕ) (v : Lattice) :
    (∑ i : Vib.Sites M, if rad (siteLabel i-v) ≤ 5*2^j then
      (((2^j:ℕ):ℝ)^4)⁻¹ else 0) ≤ 121*((2:ℝ)^j)⁻¹ := by
  let S := univ.filter fun i : Vib.Sites M => rad (siteLabel i-v) ≤ 5*2^j
  have inj : Function.Injective (siteLabel (M := M)) := by
    intro i k e
    simp only [siteLabel,Prod.mk.injEq] at e
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have count : S.card ≤ (around v (5*2^j)).card :=
    card_le_card_of_injOn siteLabel (fun _ m => around_iff.mpr (mem_filter.mp m).2) inj.injOn
  have one : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have size : (S.card:ℝ) ≤ 121*((2:ℝ)^j)^2 := by
    refine (Nat.cast_le.mpr count).trans ?_
    rw [around_count]
    push_cast
    rw [show (121:ℝ) = 11^2 by norm_num,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [one]) _
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_right size (by positivity)).trans ?_
  calc
    _ = 121*((2:ℝ)^j)⁻¹*((2:ℝ)^j)⁻¹ := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ one)

private lemma col_sum (M k : ℕ) (v : Lattice) :
    (∑ i : Vib.Mod.Idx M k, colWeight v i) ≤ 14520 := by
  rw [Fintype.sum_prod_type,sum_comm]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (col_scales k)
    (by norm_num : (0:ℝ) ≤ 121)).trans_eq (by norm_num))
  rw [mul_sum]
  exact sum_le_sum fun d _ => col_level M d.1.val v

private lemma col_decay {s a : ℝ} (hs : 0 < s) (ha : 32*s ≤ a) :
    exp (-a/32) ≤ s⁻¹ ∧ s^40 * exp (-a/32) ≤ (Nat.factorial 40:ℝ) := by
  rw [neg_div,exp_neg]
  have le : s ≤ a/32 := by linarith only [ha]
  refine ⟨inv_anti₀ hs (by linarith only [le,add_one_le_exp (a/32)]),?_⟩
  have pos : 0 < (Nat.factorial 40:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have poly := (div_le_iff₀ pos).mp (pow_div_factorial_le_exp s hs.le 40)
  rw [← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm (Nat.factorial 40:ℝ)]
  exact poly.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr le) pos.le)

private lemma col_cost {M k : ℕ} (α : Vib.Mod.Idx M k → ℝ)
    (ha : ∀ i, 32*(2:ℝ)^i.2.1.val ≤ α i) (v : Lattice) :
    columnCost univ (colWeight v) colFactor α ≤
      14520^4 * (|wallConstant| * (Nat.factorial 40:ℝ)) := by
  let W := colWeight (M := M) (k := k) v
  let B := |wallConstant| * (Nat.factorial 40:ℝ)
  have nn (i) : 0 ≤ W i := by unfold W colWeight; dsimp only; split <;> positivity
  have term (i) : W i * colFactor i ^ 4 * (wallConstant * exp (-α i/32)) ≤ W i * B := by
    have drop := (col_decay (by positivity) (ha i)).2
    rw [mul_assoc,colFactor,← pow_mul,mul_left_comm _ wallConstant]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self _) drop (by positivity)
      (abs_nonneg _)) (nn i)
  have pos : 0 ≤ ∑ i, W i := sum_nonneg fun i _ => nn i
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => term i) (pow_nonneg pos 3)).trans ?_
  rw [← sum_mul,← mul_assoc,← pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos (col_sum M k v) 4)
    (by unfold B; positivity)

private lemma col_total {M k : ℕ} (α : Vib.Mod.Idx M k → ℝ)
    (ha : ∀ i, 32*(2:ℝ)^i.2.1.val ≤ α i) :
    (∑ i, wallConstant * exp (-α i/32)) ≤ (M:ℝ)^2 * (|wallConstant| * 120) := by
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum (g := fun _ => |wallConstant| * 120) fun i _ => ?_).trans_eq ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (col_scales k) (abs_nonneg wallConstant))
    rw [mul_sum]
    exact sum_le_sum fun d _ => mul_le_mul (le_abs_self _)
      (col_decay (by positivity) (ha (i,d))).1 (exp_pos _).le (abs_nonneg _)
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,pow_two]

theorem col_budget : ∃ K : ℝ, 0 < K ∧ ∀ (R k : ℕ) (α : Vib.Mod.Idx (100*R) k → ℝ),
    (∀ i, 32*(2:ℝ)^i.2.1.val ≤ α i) →
    (∑ i, wallConstant*Real.exp (-α i/32)) +
      (∑ v ∈ Concrete.square (100*R), columnCost univ (colWeight v) colFactor α) ≤ K*(R:ℝ)^2/4 := by
  let A := |wallConstant| * 120
  let B : ℝ := 14520^4 * (|wallConstant| * (Nat.factorial 40:ℝ))
  refine ⟨40000*(A+B+1),by unfold A B; positivity,?_⟩
  intro R k α ha
  have card : (Concrete.square (100*R)).card = (100*R)^2 := by
    simp only [Concrete.square,card_product,Int.card_Ico,pow_two]
    congr 1 <;> omega
  refine (add_le_add (col_total α ha) (sum_le_sum fun v _ => col_cost α ha v)).trans ?_
  rw [sum_const,card,nsmul_eq_mul,Nat.cast_pow,← mul_add]
  refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)).trans_eq ?_
  push_cast
  change (100*(R:ℝ))^2*(A+B+1) = _
  ring

end Orient.Swap.Str
