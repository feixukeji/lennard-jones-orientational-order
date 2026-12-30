import SunHu.VibLimit

/-! §B.3. Compress the four regimes of the trace discrepancy, after
multiplication by the mass measure, into one integrable envelope.
Its antiderivative gives a uniform charge per chart group, including
nonidentical group sizes. -/
open Real Set Filter Topology Finset
noncomputable section
namespace SunHu.Vib

def traceKernel (r x : ℝ) :=
  if x < 1 then x * (1+log (1/x))
  else if x ≤ √r then x^((-2):ℝ) + r^((-3:ℝ)/4)
  else if x ≤ r then √(log (2*r)) * (x^((-3):ℝ) + r^((-3:ℝ)/4)*x^((-1):ℝ))
  else r * (x^((-4):ℝ) + r^((-3:ℝ)/4)*x^((-2):ℝ))

theorem sqrt_log {r : ℝ} (h : 1 ≤ r) :
    √(log (2*r)) ≤ 2*r^((1:ℝ)/4) := by
  have p := one_pos.trans_le h
  have a := Real.log_le_sub_one_of_pos (sqrt_pos_of_pos p)
  rw [log_sqrt p.le] at a
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [log_mul (by norm_num) p.ne',mul_pow,←rpow_mul_natCast p.le,
    show (1:ℝ)/4*↑(2:ℕ) = 1/2 by norm_num,←sqrt_eq_rpow]
  linarith [Real.log_le_sub_one_of_pos (two_pos : (0:ℝ)<2),sqrt_nonneg r]

theorem first_band {r x : ℝ} (hr : 1 ≤ r) (hx : 1 ≤ x) (u : x ≤ √r) :
    x^((-2):ℝ) + r^((-3:ℝ)/4) ≤ 2*x^((-3:ℝ)/2) := by
  have a := one_pos.trans_le hx
  have e : r^((-3:ℝ)/4) = (√r)^((-3:ℝ)/2) := by
    rw [sqrt_eq_rpow,←rpow_mul (zero_le_one.trans hr)]
    norm_num
  rw [e,two_mul]
  exact add_le_add (rpow_le_rpow_of_exponent_le hx (by norm_num))
    (rpow_le_rpow_of_nonpos a u (by norm_num))

theorem second_band {r x : ℝ} (hr : 1 ≤ r) (hx : 1 ≤ x) (u : √r < x) (v : x ≤ r) :
    √(log (2*r)) * (x^((-3):ℝ) + r^((-3:ℝ)/4)*x^((-1):ℝ)) ≤
      4*x^((-3:ℝ)/2) := by
  have a := one_pos.trans_le hx
  have b := one_pos.trans_le hr
  have e : r^((1:ℝ)/4) ≤ x^((1:ℝ)/2) := by
    have z := rpow_le_rpow (sqrt_nonneg _) u.le (show (0:ℝ) ≤ 1/2 by norm_num)
    rw [sqrt_eq_rpow,←rpow_mul b.le] at z
    norm_num at z
    exact z
  have j : r^((1:ℝ)/4) * x^((-3):ℝ) ≤ x^((-3:ℝ)/2) := by
    apply (mul_le_mul_of_nonneg_right e (by positivity)).trans
    rw [←rpow_add a]
    exact rpow_le_rpow_of_exponent_le hx (by norm_num)
  have f : r^((1:ℝ)/4) * (r^((-3:ℝ)/4)*x^((-1):ℝ)) ≤ x^((-3:ℝ)/2) := by
    rw [←mul_assoc,←rpow_add b]
    apply (mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_nonpos a v (by norm_num : (1:ℝ)/4 + -3/4 ≤ 0)) (by positivity)).trans
    rw [←rpow_add a]
    norm_num
  apply (mul_le_mul_of_nonneg_right (sqrt_log hr) (by positivity :
      0 ≤ x^((-3):ℝ) + r^((-3:ℝ)/4)*x^((-1):ℝ))).trans
  linarith

theorem final_band {r x : ℝ} (hr : 1 ≤ r) (u : r ≤ x) :
    r * (x^((-4):ℝ) + r^((-3:ℝ)/4)*x^((-2):ℝ)) ≤
      2*x^((-3:ℝ)/2) := by
  have hx := hr.trans u
  have a := one_pos.trans_le hx
  have b := one_pos.trans_le hr
  rw [mul_add,two_mul,←mul_assoc]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_right u (by positivity)).trans
    rw [mul_comm,←rpow_add_one a.ne']
    exact rpow_le_rpow_of_exponent_le hx (by norm_num)
  · rw [mul_comm r,←rpow_add_one b.ne']
    apply (mul_le_mul_of_nonneg_right
      (rpow_le_rpow b.le u (by norm_num : (0:ℝ) ≤ -3/4+1)) (by positivity)).trans
    rw [←rpow_add a]
    exact rpow_le_rpow_of_exponent_le hx (by norm_num)

theorem kernel_bound {r x : ℝ} (hr : 1 ≤ r) (hx : 0 < x) :
    traceKernel r x ≤ 16*(1+x)^((-3:ℝ)/2) := by
  have f {y : ℝ} (a : 0 < y) (h : 1+x ≤ 2*y) :
      4*y^((-3:ℝ)/2) ≤ 16*(1+x)^((-3:ℝ)/2) := by
    have t := rpow_le_rpow_of_nonpos (by positivity) h (by norm_num : (-3:ℝ)/2 ≤ 0)
    rw [mul_rpow zero_le_two a.le] at t
    have b : (1:ℝ)/4 ≤ 2^((-3:ℝ)/2) := by
      have k := rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
        (show -(2:ℝ) ≤ -3/2 by norm_num)
      norm_num [Real.rpow_neg zero_le_two] at k
      rw [neg_div,Real.rpow_neg zero_le_two]; exact k
    linarith [mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ y^((-3:ℝ)/2))]
  unfold traceKernel
  split
  next h =>
    apply le_trans _ (f one_pos (by linarith))
    rw [one_rpow]
    have k := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (one_div_pos.mpr hx)) hx.le
    rw [mul_sub,mul_one_div_cancel hx.ne'] at k
    linarith
  next h =>
    have p : 1 ≤ x := le_of_not_gt h
    apply le_trans _ (f hx (by linarith))
    have z : 0 < x^((-3:ℝ)/2) := by positivity
    split
    next e => linarith [first_band hr p e]
    next e =>
      split
      next v => exact second_band hr p (lt_of_not_ge e) v
      next v => linarith [final_band hr (le_of_not_ge v)]




theorem decrease {P f : ℝ → ℝ} {m : ℝ}
    (hp : ∀ x ≥ m, DifferentiableAt ℝ P x)
    (hf : ∀ x ≥ m, DifferentiableAt ℝ f x)
    (rate : ∀ x ≥ m, deriv f x ≤ -deriv P x)
    {b : ℝ} (e : m ≤ b) : P b + f b ≤ P m + f m := by
  have a (x : ℝ) (h : x ∈ Ici m) := (hp x h).add (hf x h)
  have z : AntitoneOn (P+f) (Ici m) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun x h => (a x h).continuousAt.continuousWithinAt
    · exact fun x h => (a x (interior_subset h)).differentiableWithinAt
    · intro x h
      have u : m ≤ x := interior_subset h
      rw [deriv_add (hp x u) (hf x u)]
      linarith [rate x u]
  exact z (mem_Ici.mpr le_rfl) (mem_Ici.mpr e) e

theorem integrate {P f : ℝ → ℝ} {m : ℝ}
    (hp : ∀ x ≥ m, DifferentiableAt ℝ P x)
    (hf : ∀ x ≥ m, DifferentiableAt ℝ f x)
    (rate : ∀ x ≥ m, |deriv f x| ≤ -deriv P x)
    {b : ℝ} (e : m ≤ b) : |f m-f b| ≤ P m-P b := by
  have a := decrease hp hf (fun x h => (abs_le.mp (rate x h)).2) e
  have n (x) (h : m ≤ x) : deriv (-f) x ≤ -deriv P x := by
    rw [(hf x h).hasDerivAt.neg.deriv]
    linarith [(abs_le.mp (rate x h)).1]
  have z := decrease hp (fun x h => (hf x h).neg) n e
  rw [Pi.neg_apply,Pi.neg_apply] at z
  rw [abs_le]
  constructor <;> linarith

/-- A chart scale r contributes C·r·traceKernel r (r·m) to the bound
on the mass derivative. This already includes the mass factor. -/
def antideriv (r m : ℝ) := 32*(1+r*m)^((-1:ℝ)/2)

theorem antideriv_slope {r m : ℝ} (hr : 1 ≤ r) (hm : 0 < m) :
    HasDerivAt (antideriv r) (-(16*r*(1+r*m)^((-3:ℝ)/2))) m := by
  have a := one_pos.trans_le hr
  have t := (((hasDerivAt_id' m).const_mul r).const_add 1).rpow_const
    (p:=(-1:ℝ)/2) (.inl (by dsimp; positivity))
  apply (t.const_mul 32).congr_deriv
  rw [show (-1:ℝ)/2-1 = -3/2 by norm_num]
  ring

theorem trace_groups {ι : Type*} [Fintype ι] (r c : ι → ℝ)
    (scale : ∀ i, 1 ≤ r i) (nn : ∀ i, 0 ≤ c i) {m : ℝ} (hm : 0 < m)
    {f : ℝ → ℝ} (df : ∀ x ≥ m, DifferentiableAt ℝ f x)
    (rate : ∀ x ≥ m, |deriv f x| ≤ ∑ i, c i * (r i * traceKernel (r i) (r i*x)))
    (gauss : Tendsto f atTop (𝓝 0)) :
    |f m| ≤ 32*∑ i, c i := by
  let P (x : ℝ) := ∑ i, c i*antideriv (r i) x
  let T (x : ℝ) := ∑ i, c i * (-(16*r i*(1+r i*x)^((-3:ℝ)/2)))
  have d (x) (hx : m ≤ x) : HasDerivAt P (T x) x :=
    HasDerivAt.fun_sum (fun i _ =>
      (antideriv_slope (scale i) (hm.trans_le hx)).const_mul (c i))
  have a (x) (hx : m ≤ x) : |deriv f x| ≤ -deriv P x := by
    rw [(d x hx).deriv]
    apply (rate x hx).trans
    unfold T
    rw [←sum_neg_distrib]
    refine sum_le_sum fun i _ => ?_
    have rp := one_pos.trans_le (scale i)
    have b := kernel_bound (scale i) (mul_pos rp (hm.trans_le hx))
    linarith [mul_le_mul_of_nonneg_left b (mul_nonneg (nn i) rp.le)]
  have pos (x) (hx : m ≤ x) : 0 ≤ P x := by
    have xp := hm.trans_le hx
    apply sum_nonneg
    intro i _
    have rp := one_pos.trans_le (scale i)
    exact mul_nonneg (nn i) (by unfold antideriv; positivity)
  have b : P m ≤ 32*∑ i, c i := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have rp := one_pos.trans_le (scale i)
    have e := Real.rpow_le_one_of_one_le_of_nonpos
      (show 1 ≤ 1+r i*m from le_add_of_nonneg_right (by positivity))
      (by norm_num : (-1:ℝ)/2 ≤ 0)
    unfold antideriv
    linarith [mul_le_mul_of_nonneg_left e (nn i)]
  have k : Tendsto (fun x => |f m-f x|) atTop (𝓝 |f m|) := by
    simpa only [sub_zero] using (gauss.const_sub (f m)).abs
  apply le_of_tendsto k
  filter_upwards [eventually_ge_atTop m] with x hx
  exact (integrate (fun y h => (d y h).differentiableAt) df a hx).trans
    ((sub_le_self _ (pos _ hx)).trans b)

end SunHu.Vib

