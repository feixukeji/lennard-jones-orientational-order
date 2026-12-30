import Orient.Thin.Convolution
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Exponential generating series for a finite gas and the logarithm
of its partition function. -/
noncomputable section
open Filter Topology Finset
namespace Orient.Thin.Cluster

def SeriesBound (a : ℕ → ℝ) := Summable fun n => |a n| * 2^n / n.factorial

def series (a : ℕ → ℝ) (t : ℝ) := ∑' n, a n * t^n / n.factorial

def primitive (a : ℕ → ℝ) (t : ℝ) := ∑' n : ℕ, a n * t^(n+1) / (n+1).factorial

def interval := Set.Ioo (-2 : ℝ) 2

lemma zero_mem : (0 : ℝ) ∈ interval := by norm_num [interval]
lemma one_mem : (1 : ℝ) ∈ interval := by norm_num [interval]

variable {a b : ℕ → ℝ} {t : ℝ}

lemma term_bound (a : ℕ → ℝ) (n : ℕ) (ht : t ∈ interval) :
    ‖a n * t^n / n.factorial‖ ≤ |a n| * 2^n / n.factorial := by
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_pow,Nat.abs_cast]
  have h : |t| ≤ 2 := (abs_lt.mpr ht).le
  gcongr

lemma SeriesBound.summable (h : SeriesBound a) (ht : t ∈ interval) :
    Summable fun n => a n * t^n / n.factorial :=
  Summable.of_norm_bounded h fun n => term_bound _ n ht

lemma SeriesBound.primitive_summable (h : SeriesBound a) (ht : t ∈ interval) :
    Summable fun n => a n * t^(n+1) / (n+1).factorial := by
  have h' : Summable fun n => |a n| * 2^n / n.factorial := h
  refine Summable.of_norm_bounded (h'.mul_right 2) (fun n => ?_)
  have h1 : (n.factorial : ℝ) ≤ (n+1).factorial := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_pow,Nat.abs_cast,
    div_mul_eq_mul_div,mul_assoc,pow_succ]
  have h2 : |t| ≤ 2 := (abs_lt.mpr ht).le
  gcongr

lemma derivative_term (a : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x => a n * x^(n+1) / (n+1).factorial) (a n * t^n / n.factorial) t := by
  have h := ((hasDerivAt_pow (n+1) t).const_mul (a n)).div_const ((n+1).factorial : ℝ)
  rw [Nat.add_sub_cancel] at h
  convert h using 1
  rw [Nat.factorial_succ,Nat.cast_mul]
  field_simp

lemma SeriesBound.derivative (h : SeriesBound a) (ht : t ∈ interval) :
    HasDerivAt (primitive a) (series a t) t :=
  hasDerivAt_tsum_of_isPreconnected (g := fun n x => a n * x^(n+1) / (n+1).factorial)
    (g' := fun n x => a n * x^n / n.factorial) h isOpen_Ioo isPreconnected_Ioo
    (fun n x _ => derivative_term a n x) (fun n _ hx => term_bound a n hx)
    zero_mem (h.primitive_summable zero_mem) ht

lemma series_succ (h : SeriesBound a) (ht : t ∈ interval) :
    series a t = a 0 + primitive (fun n => a (n+1)) t := by
  rw [series,(h.summable ht).tsum_eq_zero_add]; simp [primitive]

def Recurrence (a b : ℕ → ℝ) :=
  ∀ n, a (n+1) = ∑ j ∈ range (n+1), (n.choose j : ℝ) * (b j * a (n-j))

lemma series_mul (ha : SeriesBound a) (hb : SeriesBound b) (hr : Recurrence a b)
    (ht : t ∈ interval) :
    series b t * series a t = series (fun n => a (n+1)) t := by
  unfold series
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (hb.summable ht).norm (ha.summable ht).norm]
  refine tsum_congr fun n => ?_
  dsimp only
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    b i * t^i / i.factorial * (a j * t^j / j.factorial)),hr n,sum_mul,sum_div]
  refine sum_congr rfl fun j hj => ?_
  have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
  have h1 : (n.choose j : ℝ) * j.factorial * (n-j).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have h2 : t^j * t^(n-j) = t^n := by rw [← pow_add,Nat.add_sub_of_le hjn]
  field_simp
  rw [← h1,← h2]; ring

theorem log_series (ha : SeriesBound a) (ha' : SeriesBound fun n => a (n+1))
    (hb : SeriesBound b) (h0 : a 0 = 1) (hr : Recurrence a b) :
    Real.log (∑' n, a n / n.factorial) = ∑' n, b n / (n+1).factorial := by
  let F := fun t => series a t * Real.exp (-primitive b t)
  have hd (t) (ht : t ∈ interval) : HasDerivAt F 0 t := by
    have h1 : HasDerivAt (series a) (series b t * series a t) t := by
      rw [series_mul ha hb hr ht]
      refine ((ha'.derivative ht).const_add (a 0)).congr_of_eventuallyEq ?_
      exact (isOpen_Ioo.eventually_mem ht).mono fun _ hs => series_succ ha hs
    have h2 := h1.fun_mul (hb.derivative ht).neg.exp
    rw [show series b t * series a t * Real.exp ((-primitive b) t) +
        series a t * (Real.exp ((-primitive b) t) * -series b t) = 0 by ring] at h2
    exact h2
  have he : F 1 = F 0 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) one_mem zero_mem
  have hz : F 0 = 1 := by simp [F,series_succ ha zero_mem,primitive,h0]
  rw [hz] at he
  unfold F at he
  rw [Real.exp_neg,← div_eq_mul_inv,div_eq_one_iff_eq (Real.exp_pos _).ne'] at he
  have hlog := congrArg Real.log he
  rw [Real.log_exp] at hlog
  simpa only [series,primitive,one_pow,mul_one] using hlog

end Orient.Thin.Cluster
