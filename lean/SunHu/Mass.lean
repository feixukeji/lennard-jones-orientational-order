import SunHu.Rectangle

/-! Interior iterations and the mass comparison in Appendix B. -/
open Finset Real
noncomputable section
namespace SunHu.Mass

theorem iterate {a : ℝ} (ha : 0 ≤ a) {v e : ℕ → ℝ} {n : ℕ}
    (step : ∀ i < n, v i ≤ e i + a*v (i+1)) :
    v 0 ≤ (∑ i ∈ range n, a^i * e i) + a^n * v n := by
  have h (i) (hi : i ∈ range n) : a^i*v i - a^(i+1)*v (i+1) ≤ a^i*e i := by
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left (step i (mem_range.mp hi)) (pow_nonneg ha i)]
  have k := sum_le_sum h
  rw [sum_range_sub' (fun i => a^i*v i),pow_zero,one_mul] at k
  exact sub_le_iff_le_add.mp k

/-- n may be any depth for which the last-scale loss can be absorbed.
In the article n = (log₂ r)/2 + O(1). -/
theorem centered {C r : ℝ} (hc : 0 ≤ C) {B : ℕ → ℝ} {n : ℕ}
    (depth : r^2 ≤ (32:ℝ)^n)
    (step : ∀ i < n, B i ≤ C*r^2*4^i + B (i+1)/32) (last : B n ≤ C*r^4) :
    B 0 ≤ 3*C*r^2 := by
  have h := iterate (a:=1/32) (v:=B) (e:=fun i => C*r^2*4^i)
    (by norm_num) (n:=n) (by intro i hi; linarith [step i hi])
  have k : ∑ i ∈ range n, (1/8:ℝ)^i ≤ 2 := by
    linarith [geom_sum_mul_neg (1/8:ℝ) n,show 0 ≤ (1/8:ℝ)^n by positivity]
  have f (i : ℕ) : (1/32:ℝ)^i*(C*r^2*4^i) = C*r^2*(1/8)^i := by
    rw [show (1/8:ℝ) = (1/32)*4 by norm_num,mul_pow]; ring
  simp only [f,←mul_sum] at h
  have a : (1/32:ℝ)^n*B n ≤ C*r^2 := by
    rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left depth (by positivity : 0 ≤ C*r^2)]
  linarith [mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ C*r^2)]

/-- Eight steps turn a quadratic initial error into x⁻⁶.
The additive tail is not multiplied by the initial error. -/
theorem absolute {C x E : ℝ} (hc : 1 ≤ C) (hx : 1 ≤ x) (he : 0 ≤ E)
    {B : ℕ → ℝ} (step : ∀ i < 8, B i ≤ E + C/x*B (i+1))
    (last : B 8 ≤ C*(1+x^2)) :
    B 0 ≤ 8*C^7*E + 2*C^9/x^6 := by
  have cp : 0 < C := by linarith
  have xp : 0 < x := by linarith
  have h := iterate (v:=B) (e:=fun _ => E) (a:=C/x) (by positivity) step
  have b (i) (hi : i ∈ range 8) : (C/x)^i*E ≤ C^7*E := by
    apply mul_le_mul_of_nonneg_right _ he
    exact (pow_le_pow_left₀ (by positivity) (div_le_self cp.le hx) i).trans
      (pow_le_pow_right₀ hc (Nat.le_of_lt_succ (mem_range.mp hi)))
  apply h.trans
  apply add_le_add
  · simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat,mul_assoc] using sum_le_sum b
  · have k : B 8 ≤ 2*C*x^2 := by
      have : 1 ≤ x^2 := one_le_pow₀ hx
      linarith [mul_le_mul_of_nonneg_left this cp.le]
    apply (mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ (C/x)^8)).trans
    exact le_of_eq (by field_simp)




open Set Filter Topology MeasureTheory

/-- The small error in the potential is converted to a derivative
error at the square root scale on the interior interval (§B.4). -/
theorem difference_quotient {x h C ε : ℝ} (p : 0 < h) (c : 0 ≤ C)
    {f g : ℝ → ℝ}
    (hf : ∀ y ∈ Icc x (x+h), DifferentiableAt ℝ f y)
    (hg : ∀ y ∈ Icc x (x+h), DifferentiableAt ℝ g y)
    (small : ∀ y ∈ Icc x (x+h), |f y-g y| ≤ ε)
    (lf : ∀ y ∈ Icc x (x+h), |deriv f x-deriv f y| ≤ C*(y-x))
    (lg : ∀ y ∈ Icc x (x+h), |deriv g x-deriv g y| ≤ C*(y-x)) :
    |deriv f x-deriv g x| ≤ 2*C*h + 2*ε/h := by
  have w : x < x+h := by linarith
  have d (y) (e : y ∈ Icc x (x+h)) : HasDerivAt (fun t => f t-g t)
      (deriv f y-deriv g y) y := (hf y e).hasDerivAt.sub (hg y e).hasDerivAt
  obtain ⟨y,hy,v⟩ := exists_hasDerivAt_eq_slope _ _ w
    (fun y e => (d y e).continuousAt.continuousWithinAt)
    (fun y e => d y (Ioo_subset_Icc_self e))
  rw [add_sub_cancel_left] at v
  have a : |deriv f y-deriv g y| ≤ 2*ε/h := by
    rw [v,abs_div,abs_of_pos p]
    apply div_le_div_of_nonneg_right _ p.le
    exact (abs_sub _ _).trans (by linarith [small _ (left_mem_Icc.mpr w.le),small _ (right_mem_Icc.mpr w.le)])
  have z := Ioo_subset_Icc_self hy
  have l := abs_le.mp (lf y z)
  have m := abs_le.mp (lg y z)
  have k := abs_le.mp a
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left z.2 c]

/-- Integrate the trace comparison from infinity to the prescribed
mass without imposing any joint coupling across masses. -/
theorem trace_at {m C : ℝ} {f T : ℝ → ℝ}
    (h : Tendsto f atTop (𝓝 0))
    (der : ∀ r, m ≤ r → HasDerivAt f (-(r*T r)) r)
    (int : ∀ b ≥ m, IntervalIntegrable (fun r => r*T r) volume m b)
    (bound : ∀ b ≥ m, |∫ r in m..b, r*T r| ≤ C) : |f m| ≤ C := by
  have k : Tendsto (fun b => |f m-f b|) atTop (𝓝 |f m|) := by
    simpa only [sub_zero] using (h.const_sub (f m)).abs
  apply le_of_tendsto k
  filter_upwards [eventually_ge_atTop m] with b hb
  have hr (r) (a : r ∈ uIcc m b) : HasDerivAt (-f) (r*T r) r := by
    rw [uIcc_of_le hb] at a
    simpa using (der r a.1).neg
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hr (int b hb)
  simp only [Pi.neg_apply,neg_sub_neg] at e
  exact e ▸ bound b hb

end SunHu.Mass

