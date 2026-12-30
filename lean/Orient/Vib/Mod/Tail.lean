import Orient.Vib.Mod.Ramp
import Orient.Vib.Mod.Work

/-! Summing the activation cost without a factor depending on the top bit. -/
noncomputable section
open Real Finset Orient.Concrete Orient.Vib.FinVol
namespace Orient.Vib.Mod

lemma test_count (j : ℕ) : Fintype.card (Test j) ≤ 60 := by
  unfold Test
  rw [Fintype.card_fin]
  by_cases e : 2^j = (1:ℕ)
  · simp only [tests,ite_eq_left e]
    exact le_rfl
  simp only [tests,ite_eq_right e]
  exact (by decide : 48 ≤ 60)

lemma dyadic_sum {r : ℝ} (hr : 1 ≤ r) {i j : ℕ} (h : i ≤ j) :
    ∑ n ∈ Ico i j, exp (-r*2^n) ≤ 2*exp (-r*2^i) := by
  let g := fun n : ℕ => exp (-r*2^n)
  have s (n : ℕ) : g n ≤ 2*(g n - g (n+1)) := by
    have e : 2 ≤ exp (r*2^n) :=
      (show 2 ≤ r*2^n+1 by
        linarith [one_le_mul_of_one_le_of_one_le hr (one_le_pow₀
          (show (1:ℝ) ≤ 2 by norm_num) (n := n))]).trans (add_one_le_exp _)
    have u := mul_le_mul_of_nonneg_left e (exp_pos (-r*2^(n+1))).le
    rw [← exp_add,show -r*2^(n+1)+r*2^n = -r*2^n by ring] at u
    unfold g; linarith
  have a := sum_le_sum (s := Ico i j) (fun n _ => s n)
  rw [← mul_sum] at a
  have e := sum_Ico_sub (fun n => -g n) h
  simp only [neg_sub_neg] at e
  rw [e] at a
  exact a.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (exp_pos _).le) (by norm_num))

variable {k l : ℕ} {a : Params} {c A : ℝ}

lemma activation_sum (ha : 0 < A) (hβ : 0 < a.β) (hr : 1 ≤ rate a c*a.β)
    (hc : 2*a.c ≤ rate a c) (h : k ≤ l) (M : ℕ) :
    ∑ p ∈ later M k l, A*exp (-(rate a c*a.β*2^p.2.1.val)) ≤
      (120*A)*sites M*(step a k l)^2 := by
  let r := rate a c*a.β
  let F := fun (_ : Sites M) (j : ℕ) (_ : Test j) => A*exp (-(r*2^j))
  have w (i : Sites M) :
      ∑ j ∈ Ico (k+1) (l+1), ∑ u, F i j u ≤ (120*A)*(step a k l)^2 := by
    calc
      _ ≤ ∑ j ∈ Ico (k+1) (l+1), 60*A*exp (-r*2^j) := by
        apply sum_le_sum
        intro j _
        simp only [F,sum_const,card_univ,nsmul_eq_mul,neg_mul,← mul_assoc]
        gcongr
        exact_mod_cast test_count j
      _ = 60*A*∑ j ∈ Ico (k+1) (l+1), exp (-r*2^j) := (mul_sum ..).symm
      _ ≤ 60*A*(2*exp (-r*2^(k+1))) :=
        mul_le_mul_of_nonneg_left (dyadic_sum hr (Nat.succ_le_succ h)) (by positivity)
      _ = 120*A*exp (-r*2^(k+1)) := by ring
      _ ≤ _ := by
        rw [step,min_eq_left h,sq,← exp_add]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Real.exp_le_exp]
        unfold r
        linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hβ.le)
          (show 0 ≤ (2:ℝ)^(k+1) by positivity)]
  refine (later_sum k l F).trans_le ((sum_le_sum fun i _ => w i).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,sites]
  ring

end Orient.Vib.Mod
