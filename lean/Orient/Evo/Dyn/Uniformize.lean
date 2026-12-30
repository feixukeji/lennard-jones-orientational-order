import Orient.Evo.Comparison
import Orient.Evo.Attempt

/-! Backward Poisson polynomials paired with the proposed forward solution.
The derivative has just one boundary term, plus the charge source. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace Orient.Evo.Dyn

def coef (K : ℝ) (n : ℕ) (t : ℝ) :=
  Real.exp (-(K*(1-t))) * (K*(1-t))^n / n.factorial

def approx (K : ℝ) (F : ℕ → ℝ → ℝ) (N : ℕ) (t : ℝ) :=
  ∑ n ∈ Finset.range (N+1), coef K n t * F n t

def Forward (K : ℝ) (F : ℕ → ℝ → ℝ) (g : ℝ → ℝ) :=
  ∀ n, ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (F n)
    (K * (F (n+1) t - F n t) - g t) (Icc 0 1) t

variable {K : ℝ} {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ}

lemma coef_nonneg (k : 0 ≤ K) (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ coef K n t := by
  have := sub_nonneg.mpr ht.2
  unfold coef
  positivity

lemma coef_next (K t : ℝ) (n : ℕ) :
    HasDerivWithinAt (coef K (n+1)) (K * (coef K (n+1) t - coef K n t)) (Icc 0 1) t := by
  have w := ((hasDerivWithinAt_id t (Icc 0 1)).const_sub 1).const_mul K
  have d := (w.neg.exp.mul (w.pow (n+1))).div_const ((n+1).factorial:ℝ)
  convert d using 1
  · rfl
  simp only [coef,id,Pi.neg_apply,Pi.pow_apply,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    Nat.add_sub_cancel]
  field_simp
  ring

lemma approx_deriv (h : Forward K F g) (N : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (approx K F N)
      (K*coef K N t*F (N+1) t - (∑ n ∈ Finset.range (N+1), coef K n t)*g t)
      (Icc 0 1) t := by
  induction N with
  | zero =>
    have w := ((hasDerivWithinAt_id t (Icc 0 1)).const_sub 1).const_mul K
    have d := w.neg.exp.mul (h 0 t ht)
    simp only [coef,zero_add,Finset.range_one,Finset.sum_singleton,Nat.factorial_zero,
      Nat.cast_one,div_one,pow_zero,mul_one]
    convert d using 1
    · funext u
      simp [approx,coef]
    simp only [id,Pi.neg_apply]
    ring
  | succ n ih =>
    have e : approx K F (n+1) = fun t => approx K F n t + coef K (n+1) t * F (n+1) t :=
      funext fun t => Finset.sum_range_succ _ _
    rw [e,Finset.sum_range_succ]
    convert ih.add ((coef_next K t n).mul (h (n+1) t ht)) using 1
    ring

lemma approx_one (K : ℝ) (F : ℕ → ℝ → ℝ) (N : ℕ) :
    approx K F N 1 = F 0 1 := by
  rw [approx,Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp [coef]
  intro i _ hi
  simp [coef,zero_pow hi]

lemma coef_le (k : 0 ≤ K) (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    coef K n t ≤ K^n/n.factorial := by
  have hk := mul_nonneg k (sub_nonneg.mpr ht.2)
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (pow_nonneg hk n)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hk))).trans
      (pow_le_pow_left₀ hk (mul_le_of_le_one_right k (by linarith [ht.1])) _)) (by positivity)

lemma approx_bounds (k : 0 ≤ K) (h : Forward K F 0) {B : ℝ}
    (hb : ∀ n, ∀ t ∈ Icc (0:ℝ) 1, F n t ∈ Icc 0 B) (N : ℕ) :
    approx K F N 0 ≤ F 0 1 ∧ F 0 1 ≤ approx K F N 0 + K*(K^N/N.factorial)*B := by
  let D := fun t => K*coef K N t*F (N+1) t
  have hd (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivWithinAt (approx K F N) (D t) (Icc 0 1) t := by
    simpa [D] using approx_deriv h N ht
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have o : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have l := increasing hd (fun t ht =>
    mul_nonneg (mul_nonneg k (coef_nonneg k _ ht)) (hb _ _ ht).1) z o zero_le_one
  let C := K*(K^N/N.factorial)*B
  have d (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun s => C*s - approx K F N s) (C-D t) (Icc 0 1) t := by
    have u := ((hasDerivWithinAt_id t (Icc 0 1)).const_mul C).sub (hd t ht)
    rw [mul_one] at u
    exact u
  have u := increasing d (fun t ht => sub_nonneg.mpr
    (mul_le_mul (mul_le_mul_of_nonneg_left (coef_le k _ ht) k) (hb _ _ ht).2
      (hb _ _ ht).1 (by positivity))) z o zero_le_one
  rw [approx_one] at l
  simp only [mul_one,mul_zero,approx_one] at u
  exact ⟨l,by unfold C at u; linarith⟩

lemma forward_sum (k : 0 ≤ K) (h : Forward K F 0) {B : ℝ}
    (hb : ∀ n, ∀ t ∈ Icc (0:ℝ) 1, F n t ∈ Icc 0 B) :
    HasSum (fun n => coef K n 0 * F n 0) (F 0 1) := by
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => mul_nonneg (coef_nonneg k n z) (hb _ _ z).1)]
  have q := (((Real.summable_pow_div_factorial K).tendsto_atTop_zero.const_mul K).mul_const B)
  have t : Tendsto (fun n => approx K F n 0) atTop (𝓝 (F 0 1)) := by
    have d := (tendsto_const_nhds (x := F 0 1)).sub q
    simp only [mul_zero,zero_mul,sub_zero] at d
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le d tendsto_const_nhds
      (fun n => sub_le_iff_le_add.mpr (approx_bounds k h hb n).2)
      (fun n => (approx_bounds k h hb n).1)
  exact (tendsto_add_atTop_iff_nat 1).mp t

theorem forward_poisson (k : 0 ≤ K) (h : Forward K F 0) {B : ℝ}
    (hb : ∀ n, ∀ t ∈ Icc (0:ℝ) 1, F n t ∈ Icc 0 B) :
    ∑' n : ℕ, ENNReal.ofReal (Real.exp (-K)*K^n/n.factorial) * ENNReal.ofReal (F n 0) =
      ENNReal.ofReal (F 0 1) := by
  have t := forward_sum k h hb
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  rw [← t.tsum_eq,ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (coef_nonneg k n z) (hb _ _ z).1) t.summable]
  refine tsum_congr fun n => ?_
  rw [ENNReal.ofReal_mul (coef_nonneg k n z)]
  simp [coef]

end Orient.Evo.Dyn
