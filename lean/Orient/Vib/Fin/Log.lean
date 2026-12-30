import Orient.Vib.Fin.Bands
import Orient.Vib.Trace

/-! The individual trace at small mass. Instead of a pointwise Green
function bound, sum the variances of the block projections. -/
noncomputable section
open Real Finset Orient.Vib.Cpl
namespace Orient.Vib.FinVol

private lemma log_increment {x : ℝ} (hx : 0 ≤ x) :
    min 1 x ≤ 4*(log (1+x) - log (1+x/256)) := by
  have e : 0 < 1+x := by positivity
  have f : 0 < 1+x/256 := by positivity
  have t := Real.log_le_sub_one_of_pos (div_pos f e)
  rw [Real.log_div f.ne' e.ne'] at t
  have a : min 1 x ≤ 4*(1-(1+x/256)/(1+x)) := by
    field_simp
    rcases le_total x 1 with l|l
    · rw [min_eq_right l]; nlinarith
    rw [min_eq_left l]; nlinarith
  linarith

private lemma telescope {A : ℝ} (ha : 0 ≤ A) (n : ℕ) :
    ∑ j ∈ range n, min 1 (((2:ℝ)^j)^8*A) ≤
      4*log (1+((2:ℝ)^n)^8*A/256) := by
  induction n with
  | zero =>
    rw [sum_range_zero]
    exact mul_nonneg (by norm_num) (log_nonneg (le_add_of_nonneg_right (by positivity)))
  | succ n ih =>
    rw [sum_range_succ,pow_succ (2:ℝ) n,
      show ((2:ℝ)^n*2)^8*A/256 = ((2:ℝ)^n)^8*A by ring]
    linarith [log_increment (by positivity : 0 ≤ ((2:ℝ)^n)^8*A)]

variable {L : ℕ} {t : ℝ}

lemma mass_scale (hl : 0 < L) (ht : startMass L ≤ t) :
    Cpl.factor L (√(2*t)) ^ 4 = t/startMass L := by
  have p : (0:ℝ) < L := by exact_mod_cast hl
  have q : 0 < t := lt_of_lt_of_le (by unfold startMass; positivity) ht
  have g : (√(2*t)*L)^2 = t/startMass L := by
    rw [mul_pow,Real.sq_sqrt (by positivity),startMass,one_div,div_inv_eq_mul]; ring
  have e : 1 ≤ √(2*t)*L := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,g]
    exact (one_le_div (by unfold startMass; positivity)).mpr ht
  unfold Cpl.factor
  rw [max_eq_right e,show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (zero_le_one.trans e),g]

lemma log_sum (hl : 0 < L) (ht : startMass L ≤ t) (ht' : t ≤ 1)
    {n : ℕ} (size : ∀ j < n, ((2:ℝ)^j)^4 ≤ L) :
    ∑ j ∈ range n, variance (2^j) (Cpl.factor L (√(2*t))) ≤ 4*(1-log t) := by
  have p : (0:ℝ) < L := by exact_mod_cast hl
  have q : 0 < t := lt_of_lt_of_le (by unfold startMass; positivity) ht
  have le : ((2:ℝ)^n)^8 / 256 ≤ (L:ℝ)^2 := by
    cases n with
    | zero =>
      have w : (1:ℝ) ≤ L := by exact_mod_cast hl
      norm_num
      nlinarith
    | succ n =>
      rw [pow_succ (2:ℝ) n,show ((2:ℝ)^n*2)^8/256 = (((2:ℝ)^n)^4)^2 by ring]
      exact pow_le_pow_left₀ (by positivity) (size n (by omega)) _
  let A := (t/startMass L)⁻¹
  have ha : 0 < A := by unfold A startMass; positivity
  simp only [variance,mass_scale hl ht,div_eq_mul_inv]
  refine (telescope ha.le n).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have a : 1+((2:ℝ)^n)^8*A/256 ≤ 2/t := by
    have b := mul_le_mul_of_nonneg_right le ha.le
    have e : (L:ℝ)^2*A = 1/(2*t) := by unfold A startMass; field_simp
    rw [e] at b
    linarith [(one_le_div q).mpr ht',show 0 < 1/t by positivity,
      show 1/(2*t) = (1/t)/2 by ring,show 2/t = 2*(1/t) by ring]
  refine (Real.log_le_log (by positivity) a).trans ?_
  rw [Real.log_div (by norm_num) q.ne']
  linarith [Real.log_two_lt_d9]

theorem individual_trace {d k : ℕ} (U : Law d k) (bl : BrascampLieb)
    (hl : 0 < L) (ht : startMass L ≤ t) (ht' : t ≤ 1)
    {C : ℝ} (hc : 0 ≤ C) {n : ℕ} (b : ℕ → Band k)
    (size : ∀ j < n, ((2:ℝ)^j)^4 ≤ L)
    (dual : ∀ j < n, (b j).Dual U (C*variance (2^j) (Cpl.factor L (√(2*t))))) :
    ∑ j ∈ range n, (b j).avg U ≤ 4*C*(1-log t) := by
  refine (sum_le_sum fun j hj => (dual j (mem_range.mp hj)).bound bl).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (log_sum hl ht ht' size) hc).trans_eq (by ring)

end Orient.Vib.FinVol
