import Orient.Design.Energy

/-! Oscillation of averages on a periodic line. At the top scale consecutive
blocks have a common parent even when the period is not a dyadic integer. -/
noncomputable section
open LJ LJ.Local
namespace Orient.Evo.Low

def tol (B : ℝ) (k : ℕ) := B / Real.sqrt (2^k)

lemma tol_step {B : ℝ} (h : 0 ≤ B) (k : ℕ) : 8*tol B (k+1) ≤ 6*tol B k := by
  unfold tol
  rw [pow_succ,Real.sqrt_mul (by positivity)]
  have t := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have : 8 ≤ 6*Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  field_simp
  nlinarith

def Family (F : ℕ → ℕ → Plane) (B : ℝ) (K : ℕ) :=
  ∀ k ≤ K, ∀ n, ‖F k n - F (k+1) (n/2)‖ ≤ tol B k

variable {F : ℕ → ℕ → Plane} {B : ℝ} {K : ℕ}

lemma top_osc
    (adj : ∀ n, ‖F K (n+1) - F K n‖ ≤ 2*tol B K) (n : ℕ) :
    ‖F K n - F K 0‖ ≤ 2*n*tol B K := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F K n) _).trans ?_
    push_cast
    linarith [adj n]

lemma line_osc (h : Family F B K) (b : 0 ≤ B)
    (adj : ∀ n, ‖F K (n+1) - F K n‖ ≤ 2*tol B K) (k m : ℕ) (e : k+m = K) (n : ℕ) :
    ‖F k n - F k 0‖ ≤ 8*tol B k + 2*((n:ℝ)/2^m)*tol B K := by
  induction m generalizing k n with
  | zero =>
    rw [Nat.add_zero] at e
    subst k
    simpa using (top_osc adj n).trans
      (le_add_of_nonneg_left (show 0 ≤ 8*tol B K by unfold tol; positivity))
  | succ m ih =>
    have w : ((n/2:ℕ):ℝ)/2^m ≤ n/2^(m+1) := by
      rw [pow_succ,mul_comm _ (2:ℝ),← div_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
        (by exact_mod_cast Nat.div_mul_le_self n 2)
    have t : 0 ≤ tol B K := by unfold tol; positivity
    have a := (ih (k+1) (by omega) (n/2)).trans
      (add_le_add (tol_step b k) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 2)) t))
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F (k+1) (n/2)) _).trans ?_
    refine (add_le_add (h k (by omega) n)
      (norm_sub_le_norm_sub_add_norm_sub _ (F (k+1) 0) _)).trans ?_
    rw [norm_sub_rev (F (k+1) 0)]
    linarith [show ‖F k 0 - F (k+1) 0‖ ≤ tol B k from h k (by omega) 0]

lemma zero_mean {M : ℕ} {f : ℕ → Plane} (hM : 0 < M)
    (e : ∑ n ∈ Finset.range M, f n = 0) (h : ∀ n < M, ‖f n - f 0‖ ≤ B) : ‖f 0‖ ≤ B := by
  have q := (norm_sum_le (Finset.range M) (fun n => f n - f 0)).trans
    (Finset.sum_le_sum (fun n hn => h n (Finset.mem_range.mp hn)))
  rw [Finset.sum_sub_distrib,e,zero_sub,norm_neg,Finset.sum_const,Finset.sum_const,
    Finset.card_range,← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_natCast,nsmul_eq_mul] at q
  exact (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < M)).mp q

lemma scale_bound {a : Params} {j : ℕ} (hr : 0 < a.R j) :
    (a.M j:ℝ)/2^(a.topBit j) ≤ 400*Real.sqrt (2^(a.topBit j)) := by
  let R := (a.R j:ℝ)
  let T := (2:ℝ)^a.topBit j
  have r : 1 ≤ R := by unfold R; exact_mod_cast hr
  have t : 0 < T := by unfold T; positivity
  have d := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊R^(3/4:ℝ)⌋₊
  have u : R^(3/4:ℝ) ≤ T*2 := by
    have z := Nat.lt_floor_add_one (R^(3/4:ℝ))
    have w : (⌊R^(3/4:ℝ)⌋₊:ℝ)+1 ≤ T*2 := by
      rw [pow_succ] at d
      unfold T Params.topBit
      exact_mod_cast Nat.succ_le_of_lt d
    exact z.le.trans w
  have q : R^2 ≤ (T*2)^3 := by
    rw [← Real.rpow_natCast]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le r (by norm_num : (2:ℝ) ≤ (3/4)*↑(3:ℕ)))
      (by rw [Real.rpow_mul_natCast (by linarith : 0 ≤ R)]; gcongr)
  change ((100*a.R j:ℕ):ℝ)/T ≤ 400*Real.sqrt T
  rw [Nat.cast_mul,Nat.cast_ofNat,div_le_iff₀ t]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt t.le]
  change 100^2*R^2 ≤ _
  nlinarith [show 0 ≤ T^3 by positivity]

end Orient.Evo.Low
