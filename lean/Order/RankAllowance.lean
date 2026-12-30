import Order.SelectFrame
import Order.SelectShell

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Root
open Concrete

def rankAllowance (η B : ℝ) :=
  let C := (8*16/η+5)^2
  C*(64*C+1) + (1+(4*(200*B)/η+5)^2)*shellCharge η 1*(4/3)

theorem rank_allowance {b : Record} {η B l δ E : ℝ}
    (he : 0 < η) (bp : 0 < B) (hl : 0 < l) (hi : l ≤ 1) (dp : 0 ≤ δ) (hd : δ ≤ 1)
    (fixed : b.fixed = b.K.card) (le : (b.fixed:ℝ) ≤ E) (pay : 1 ≤ E) (n : ℕ) :
    let C := (8*16/η+5)^2
    δ*C*(64*C+1)/((2:ℝ)^n)^2 + rootCharge b η (listDepth B l) δ*(4/3) ≤
      rankAllowance η B*E := by
  intro C
  have cn : 0 ≤ C := sq_nonneg _
  have en := zero_le_one.trans pay
  have depth : listDepth B l ≤ 200*B := mul_le_of_le_one_right (by positivity) hi
  have count : (b.fixed:ℝ) + b.K.card*(4*listDepth B l/η+5)^2 ≤
      E*(1+(4*(200*B)/η+5)^2) := by
    rw [mul_add, mul_one, ← fixed]
    refine add_le_add le (mul_le_mul le ?_ (sq_nonneg _) en)
    apply pow_le_pow_left₀ (by unfold listDepth; positivity)
    exact add_le_add (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left depth (by norm_num)) he.le) le_rfl
  have charge : shellCharge η δ ≤ shellCharge η 1 := by
    unfold shellCharge
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  dsimp only [rankAllowance]
  rw [add_mul]
  apply add_le_add
  · refine (div_le_self (by positivity) (one_le_pow₀ (one_le_pow₀ (by norm_num)))).trans ?_
    rw [mul_assoc δ, mul_comm δ]
    exact mul_le_mul_of_nonneg_left (hd.trans pay) (by positivity)
  have nn : 0 ≤ shellCharge η δ := by unfold shellCharge; positivity
  unfold rootCharge
  exact (mul_le_mul_of_nonneg_right (mul_le_mul count charge nn (by positivity))
    (by norm_num : (0:ℝ) ≤ 4/3)).trans_eq (by ring)

theorem has_sum_deep {p : Period} {b : Record} {y : b.Space} {R : ℝ} {n : ℕ}
    (hp : p.L ≤ 16*2^n) (hr : 32 ≤ R) (fix : b.K.Nonempty)
    (U : Correction) (v : Labels b → Labels b → Lattice) :
    HasSum (deepShell p U b y y v R) (∑ k ∈ range (n+1), deepShell p U b y y v R k) := by
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  have large : n < k := by rw [mem_range] at hk; omega
  rw [deepShell, shallow_after hp hr large fix, compl_univ, sum_empty]

end Orient.Vib.Root
