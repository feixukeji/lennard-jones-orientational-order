import Orient.Design.Range

noncomputable section
open LJ LJ.Exp Set Real
namespace Orient.Concrete

-- (2.5) one geometric envelope for every polynomial argument.
def major (a : Params) := 1000*a.B*a.β^2

-- Table 1: scalar tests at the initial radius only.
structure Low (a : Params) : Prop where
  C : 1 ≤ a.C
  β : 2*a.C ≤ a.β
  B : 4 ≤ a.B
  n : 0 < a.normBudget
  n' : a.normBudget ≤ 1
  d : 0 < a.d
  c : 0 < a.c
  dc : a.c ≤ a.d
  rate : a.rateCost*a.κ ≤ a.c₃/4
  margin : 4*a.C ≤ a.c₃*a.β
  loss : major a ^ (a.poly+66) * exp (-a.c₄*a.β) ≤ exp (-a.d*a.β)^2
  tiny : exp (-a.d*a.β) ≤ a.normBudget/16
  logs : a.C*(2+log (major a)) ≤ a.c₂*a.β/2
  decay : a.B*exp (-a.c*a.β) ≤ 1
  shift : 8*a.C^2*a.β^2*exp (-a.c*a.β) ≤ min a.lam (a.c*a.τ/(16*a.C))

namespace Low
variable {a : Params} (h : Low a)
include h
lemma bp : 1 ≤ a.β := by linarith [h.C,h.β]
lemma cp : 0 < a.C := by linarith [h.C]
lemma Bp : (4:ℝ) ≤ a.B := by exact_mod_cast h.B
lemma βsq : a.β ≤ a.β^2 := by nlinarith [h.bp]
lemma ceil : (⌈a.β^2⌉₊ : ℝ) ≤ 2*a.β^2 := by
  linarith [Nat.ceil_lt_add_one (sq_nonneg a.β),h.βsq,h.bp]
lemma base (i : ℕ) : (4:ℝ)^i ≤ (a.B:ℝ)^i := by gcongr; exact h.Bp
lemma lower (i : ℕ) : a.β^2*4^i ≤ (a.R i:ℝ) := by
  simp only [Params.R,Nat.cast_mul,Nat.cast_pow]
  exact mul_le_mul (Nat.le_ceil _) (h.base i) (by positivity) (by positivity)
omit h in
lemma index (i : ℕ) : (i:ℝ)+1 ≤ (2:ℝ)^i := by
  exact_mod_cast (show i+1 ≤ 2^i from Nat.lt_two_pow_self)
lemma span (i : ℕ) : (i+1:ℝ)*(i+2) ≤ 2*a.R i := by
  have hu : (i:ℝ)+2 ≤ 2*(2:ℝ)^i := by linarith [index i]
  have q := mul_le_mul (index i) hu (by positivity) (by positivity)
  have e : (4:ℝ)^i = ((2:ℝ)^i)^2 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  have t : 1 ≤ a.β^2 := by linarith [h.βsq,h.bp]
  have l := (le_mul_of_one_le_left (show 0 ≤ (4:ℝ)^i by positivity) t).trans (h.lower i)
  rw [e] at l
  nlinarith
lemma step (i : ℕ) : i+1 ≤ a.scale i := by
  have hi : i ≤ a.topBit i := by
    apply Nat.le_log_of_pow_le (by decide)
    apply Nat.le_floor
    push_cast
    have t : 1 ≤ a.β^2 := by linarith [h.βsq,h.bp]
    have l := (le_mul_of_one_le_left (show 0 ≤ (4:ℝ)^i by positivity) t).trans (h.lower i)
    have e : (4:ℝ)^i = ((2:ℝ)^i)^2 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
    rw [e] at l
    calc
      _ = (((2:ℝ)^i)^2)^(1/2:ℝ) := by
        rw [← Real.sqrt_eq_rpow,Real.sqrt_sq (by positivity)]
      _ ≤ _ := (Real.rpow_le_rpow (by positivity) l (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le ((one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans l)
          (by norm_num))
  exact (show i+1 ≤ 2^i from Nat.lt_two_pow_self).trans (Nat.pow_le_pow_right (by decide) hi)
lemma Rβ (i : ℕ) : a.β ≤ (a.R i:ℝ) :=
  h.βsq.trans ((le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by norm_num))).trans (h.lower i))
lemma Mβ (i : ℕ) : a.β ≤ (a.M i:ℝ) := by
  simp only [Params.M,Nat.cast_mul,Nat.cast_ofNat]
  linarith [h.Rβ i,h.bp]
lemma shift_bound (i : ℕ) :
    a.R i * (4*a.C^2*exp (-a.c*a.β)^(i+1)) ≤ min a.lam (a.c*a.τ/(16*a.C)) := by
  simp only [Params.R,Nat.cast_mul,Nat.cast_pow,pow_succ _ i]
  calc
    _ = (4*a.C^2*⌈a.β^2⌉₊*exp (-a.c*a.β)) * (a.B*exp (-a.c*a.β))^i := by rw [mul_pow]; ring
    _ ≤ _ := (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) h.decay)).trans
      (le_trans (mul_le_mul_of_nonneg_right (by
        linarith [mul_le_mul_of_nonneg_left h.ceil (sq_nonneg a.C)]) (exp_pos _).le) h.shift)
lemma large : 1000*a.β^2 ≤ major a := by
  unfold major
  nlinarith [mul_le_mul_of_nonneg_right h.Bp (sq_nonneg a.β)]
lemma envelope (i : ℕ) : 100*(a.R i:ℝ) ≤ major a ^ (i+1) := by
  have t : 1 ≤ a.β^2 := by linarith [h.βsq,h.bp]
  have b : (a.B:ℝ) ≤ major a := by
    unfold major
    nlinarith [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α := ℝ) a.B),h.Bp]
  simp only [Params.R,Nat.cast_mul,Nat.cast_pow,pow_succ' _ i,← mul_assoc]
  exact mul_le_mul (by linarith [h.ceil,h.large,h.βsq,h.bp]) (by gcongr) (by positivity)
    (by linarith [h.large,h.βsq,h.bp])
lemma logs_bound (i : ℕ) : a.logErr i ≤ a.c₂*a.β*(i+1)/2 := by
  have t := h.Mβ i
  have z := h.bp
  have m : 0 < (a.M i:ℝ) := by linarith
  have l := Real.log_le_log m (show (a.M i:ℝ) ≤ major a ^ (i+1) by
    simpa [Params.M] using h.envelope i)
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at l
  have d : a.β/(a.M i:ℝ)^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  unfold Params.logErr
  have v := mul_le_mul_of_nonneg_left (show 1+log (a.M i)+a.β/(a.M i:ℝ)^2 ≤
    (2+log (major a))*(i+1) by linarith [Nat.cast_nonneg (α := ℝ) i]) h.cp.le
  linarith [mul_le_mul_of_nonneg_right h.logs (show (0:ℝ) ≤ i+1 by positivity)]
end Low
end Orient.Concrete
