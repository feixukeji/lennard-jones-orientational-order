import Orient.Design.Scales

noncomputable section
open Real
namespace Orient.Concrete.Low
variable {a : Params} (h : Low a)
include h

lemma margin_le (i : ℕ) :
    2*a.margin i + a.rateCost*a.κ*a.β - a.c₃*a.β ≤ 0 := by
  have t := h.Rβ i
  have z := h.bp
  have m : 0 < (a.R i:ℝ) := by linarith
  have hm : a.margin i ≤ a.C := (div_le_iff₀ (by positivity : 0 < (a.R i:ℝ)^2)).mpr
    (mul_le_mul_of_nonneg_left (by nlinarith) h.cp.le)
  linarith [h.C,h.margin,mul_le_mul_of_nonneg_right h.rate (by linarith : 0 ≤ a.β)]

lemma prefactor (i : ℕ) :
    let Z := major a ^ (i+1)
    a.C ≤ Z ∧ 1+a.β+a.R i ≤ Z ∧ (a.R i:ℝ) ≤ Z ∧
    1+a.C*a.β+7*a.normBudget ≤ Z := by
  have t := h.Rβ i
  have z := h.bp
  have z' := h.β
  have e := h.envelope i
  have b : 1 ≤ major a := by linarith [h.large,h.βsq]
  have f : major a ≤ major a^(i+1) := le_self_pow₀ b (Nat.succ_ne_zero i)
  have c := mul_le_mul_of_nonneg_right h.β (show 0 ≤ a.β by linarith)
  dsimp
  refine ⟨by linarith,by linarith,by linarith,?_⟩
  linarith [h.n',h.large,h.βsq]

lemma loss_pow (i : ℕ) :
    (major a ^ (i+1))^(a.poly+66) * exp (-a.c₄*a.β*(i+1)) ≤ a.drift i ^ 2 := by
  have ht : 0 < major a := by linarith [h.large,h.βsq,h.bp]
  have q := pow_le_pow_left₀ (by positivity) h.loss (i+1)
  rw [mul_pow,← pow_mul,mul_comm (a.poly+66), pow_mul] at q
  unfold Params.drift
  rw [show -a.c₄*a.β*(i+1) = ((i+1:ℕ):ℝ)*(-a.c₄*a.β) by push_cast; ring,
      show -a.d*a.β*(i+1) = ((i+1:ℕ):ℝ)*(-a.d*a.β) by push_cast; ring,
      exp_nat_mul, exp_nat_mul,← pow_mul (exp (-a.d*a.β)),mul_comm (i+1) 2,pow_mul]
  exact q

lemma δ_bound (i : ℕ) :
    a.δ i ≤ (major a ^ (i+1))^(a.poly+1) * exp (-a.c₄*a.β*(i+1)) := by
  have c := h.cp
  obtain ⟨u,v,_⟩ := h.prefactor i
  unfold Params.δ Params.polynomial
  rw [pow_succ' _ a.poly]
  have b : 0 < a.β := by linarith [h.bp]
  have pos : 0 < major a := by linarith [h.large,h.βsq,h.bp]
  refine mul_le_mul (mul_le_mul u (pow_le_pow_left₀ (by positivity) v _) (by positivity)
    (by positivity)) ?_ (by positivity) (by positivity)
  rw [exp_le_exp]
  linarith [h.margin_le i]

lemma delta (i : ℕ) : a.δ i ≤ exp (-a.c*a.β*(i+1)) := by
  have b : 1 ≤ major a := by linarith [h.large,h.βsq,h.bp]
  refine (h.δ_bound i).trans <| le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_pow₀ b) (show a.poly+1 ≤ a.poly+66 by omega))
    (exp_pos _).le) ((h.loss_pow i).trans ?_)
  unfold Params.drift
  rw [← exp_nat_mul, exp_le_exp]
  norm_num
  have d := h.d
  nlinarith [mul_le_mul_of_nonneg_right (show a.c ≤ 2*a.d by linarith [h.dc])
    (show 0 ≤ a.β*(i+1) from mul_nonneg (by linarith [h.bp]) (by positivity))]

lemma fees (i : ℕ) : fee a i ≤ a.drift i ∧
    fee a i ≤ a.normBudget * (1/2:ℝ)^(i+2)/4 := by
  have c := h.cp
  have n := h.n
  have hb := h.bp
  have b : 1 ≤ major a := by linarith [h.large,h.βsq]
  obtain ⟨u,_,v,w⟩ := h.prefactor i
  let Z := major a ^ (i+1)
  have z : 1 ≤ Z := one_le_pow₀ b
  have bb : 0 ≤ a.β := by linarith
  have d : 0 ≤ a.δ i := by unfold Params.δ Params.polynomial; positivity
  have bound : fee a i ≤ a.drift i ^ 2 := by
    calc
      _ ≤ Z * (Z^(a.poly+1)*exp (-a.c₄*a.β*(i+1))) * Z^7 * Z^56 := by
        unfold fee
        have zp : 0 ≤ Z := by linarith
        have h₁ := h.δ_bound i
        gcongr
      _ = Z^(a.poly+65)*exp (-a.c₄*a.β*(i+1)) := by rw [pow_add Z a.poly 65, pow_succ Z a.poly]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ z
        (show a.poly+65 ≤ a.poly+66 by omega)) (exp_pos _).le).trans (h.loss_pow i)
  have sm : a.drift i ≤ a.normBudget * (1/2:ℝ)^(i+2)/4 := by
    unfold Params.drift
    rw [show -a.d*a.β*(i+1) = ((i+1:ℕ):ℝ)*(-a.d*a.β) by push_cast; ring,exp_nat_mul,
      pow_succ,pow_succ _ (i+1),pow_succ]
    have k := mul_le_mul (pow_le_pow_left₀ (exp_pos _).le
      (show exp (-a.d*a.β) ≤ 1/2 by linarith [h.tiny,h.n']) i) h.tiny
      (exp_pos _).le (by positivity)
    linarith
  have lt : a.drift i ≤ 1 := sm.trans (by
    have g := mul_le_mul h.n' (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := i+2))
      (by positivity) zero_le_one
    linarith)
  have u' := bound.trans (pow_le_of_le_one (by unfold Params.drift; positivity) lt (by decide : 2 ≠ 0))
  exact ⟨u',u'.trans sm⟩

end Orient.Concrete.Low
