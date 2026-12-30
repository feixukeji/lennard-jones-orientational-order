import SunHu.Spacing

/-! (2.5), (2.10), (8.3) and the summation in (9.1).
Temperature thresholds precede all scale and horizon quantifiers. -/
open Real Filter Topology Finset
noncomputable section
namespace SunHu.Scale

def R (β B : ℝ) (j : ℕ) := (⌈β^2⌉₊:ℝ)*B^j
def size (β B : ℝ) (j : ℕ) := 1 + β + R β B j
def decay (d β : ℝ) (j : ℕ) := exp (-(d*β)*((j:ℝ)+1))

variable {β B : ℝ}

theorem lower (b : 1 ≤ B) (β : ℝ) (j : ℕ) : β^2 ≤ R β B j :=
  (Nat.le_ceil _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ b))

theorem size_ge (b : 1 ≤ B) (h : 1 ≤ β) (j : ℕ) : 1 ≤ size β B j := by
  unfold size
  linarith [lower b β j,sq_nonneg β]

theorem log_size (b : 1 ≤ B) (h : 1 ≤ β) (j : ℕ) :
    log (size β B j) ≤ log 4 + 2*log β + j*log B := by
  have hβ : 0 < β := by linarith
  have hB : 0 < B := by linarith
  have a : size β B j ≤ 4*β^2*B^j := by
    have k : 1+β ≤ 2*β^2 := by nlinarith
    have c : (⌈β^2⌉₊:ℝ) ≤ 2*β^2 := by
      nlinarith [Nat.ceil_lt_add_one (sq_nonneg β)]
    unfold size R
    linarith [le_mul_of_one_le_right (by positivity : 0 ≤ 2*β^2) (one_le_pow₀ (n:=j) b),
      mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ B^j)]
  apply (log_le_log (zero_lt_one.trans_le (size_ge b h j)) a).trans
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_pow,log_pow]
  norm_num

theorem small_log (a c d : ℝ) (hd : 0 < d) :
    ∀ᶠ β : ℝ in atTop, a+c*log β ≤ d*β := by
  have h : Tendsto (fun t : ℝ => (a+c*log t)/t) atTop (𝓝 0) := by
    have h₀ : Tendsto (fun t : ℝ => log t/t) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero
    simpa only [id_eq,add_div,mul_div_assoc,mul_zero,add_zero] using
      ((tendsto_const_nhds (x:=a)).div_atTop tendsto_id).add (h₀.const_mul c)
  filter_upwards [h.eventually (ge_mem_nhds hd),eventually_gt_atTop 0] with t e p
  exact (div_le_iff₀ p).mp e

theorem absorb_log (b : 1 ≤ B) (a c d : ℝ) (hc : 0 ≤ c) (hd : 0 < d) :
    ∀ᶠ β : ℝ in atTop, ∀ j : ℕ, a+c*log (size β B j) ≤ d*β*(j+1) := by
  filter_upwards [eventually_ge_atTop 1,small_log (a+c*log 4) (2*c) d hd,
    eventually_ge_atTop (c*log B/d)] with t ht e p j
  have f := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp p) (Nat.cast_nonneg (α:=ℝ) j)
  linarith [mul_le_mul_of_nonneg_left (log_size b ht j) hc]

theorem absorb_poly (b : 1 ≤ B) {C d : ℝ} (hc : 0 < C) (hd : 0 < d) (k : ℕ) :
    ∀ᶠ β : ℝ in atTop, ∀ j : ℕ,
      C * size β B j ^ k ≤ exp (d*β*(j+1)) := by
  filter_upwards [absorb_log b (log C) k d (by positivity) hd,eventually_ge_atTop 1]
    with t e ht j
  have p := zero_lt_one.trans_le (size_ge b ht j)
  rw [← log_le_iff_le_exp (by positivity),log_mul hc.ne' (by positivity),log_pow]
  exact e j

/-- E is the coefficient of β/R² in (6.1), r is Crate·κ.
Both polynomial losses, including the one in (8.3), may be combined. -/
def incoming (C E r c₃ c₄ : ℝ) (k : ℕ) (β B : ℝ) (j : ℕ) :=
  C*size β B j^k * exp (2*(E*β/R β B j^2) + r*β - c₃*β - c₄*β*(j+1))

theorem incoming_small (b : 1 ≤ B) {C E r c₃ c₄ : ℝ} (hc : 0 < C)
    (g : 0 < c₃) (g' : 0 < c₄) (rate : r ≤ c₃/4) (k p : ℕ) :
    ∀ᶠ β : ℝ in atTop, ∀ j : ℕ,
      size β B j ^ p * incoming C E r c₃ c₄ k β B j ≤ decay (c₄/2) β j := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (4*E/c₃),
    absorb_poly b hc (show 0 < c₄/2 by positivity) (p+k)] with t ht he f j
  have ht' : 0 < t := by linarith
  have z : t ≤ R t B j := by nlinarith [lower b t j]
  have u : t ≤ R t B j^2 := by nlinarith
  have rr : 0 < R t B j := ht'.trans_le z
  have small : E*t/R t B j^2 ≤ c₃*t/4 := by
    rw [div_le_iff₀ (by positivity)]
    have m : 4*E ≤ c₃*R t B j^2 := by
      linarith [(div_le_iff₀ g).mp he,mul_le_mul_of_nonneg_left u g.le]
    linarith [mul_le_mul_of_nonneg_right m ht'.le]
  unfold incoming decay
  rw [←mul_assoc,show size t B j^p * (C*size t B j^k) = C*size t B j^(p+k)
    by rw [pow_add]; ring]
  apply (mul_le_mul_of_nonneg_right (f j) (exp_pos _).le).trans
  rw [←exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right rate ht'.le,mul_pos g ht']




theorem half {d : ℝ} (hd : 0 < d) :
    ∀ᶠ t : ℝ in atTop, exp (-(d*t)) ≤ 1/2 := by
  filter_upwards [eventually_ge_atTop (1/d)] with t ht
  rw [exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by
    linarith [add_one_le_exp (d*t),(div_le_iff₀ hd).mp ht])

theorem sum_decay {d : ℝ} (h : exp (-(d*β)) ≤ 1/2) (n : ℕ) :
    ∑ i ∈ range n, decay d β i ≤ 2*exp (-(d*β)) := by
  let r := exp (-(d*β))
  have p : 0 < r := exp_pos _
  have eq (i : ℕ) : decay d β i = r^i*r := by
    unfold decay r
    rw [mul_add,mul_one,exp_add,mul_comm _ (i:ℝ),exp_nat_mul]
  simp_rw [eq]
  rw [←sum_mul]
  apply mul_le_mul_of_nonneg_right _ p.le
  have : 0 ≤ ∑ i ∈ range n, r ^ i := by positivity
  change r ≤ 1/2 at h
  nlinarith [geom_sum_mul_neg r n,pow_nonneg p.le n]

theorem shifted_sum {d : ℝ} (h : exp (-(d*β)) ≤ 1/2) (i n : ℕ) :
    ∑ j ∈ range n, decay d β (i+j) ≤ 2*decay d β i := by
  have eq (j : ℕ) : decay d β (i+j) = exp (-(d*β)*i)*decay d β j := by
    simp only [decay,Nat.cast_add,←exp_add]
    ring_nf
  simp_rw [eq]
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left (sum_decay h n) (exp_pos _).le).trans
  rw [mul_left_comm,←exp_add,decay,mul_add,mul_one]

/-- Telescoping on arbitrary normed spaces, for both the torus
corrections and the spacing drift. -/
theorem drift {V : Type*} [SeminormedAddCommGroup V] {d C : ℝ} (h : exp (-(d*β)) ≤ 1/2)
    (p : 0 ≤ C) (v : ℕ → V) (step : ∀ j, ‖v (j+1)-v j‖ ≤ C*decay d β j)
    {i j : ℕ} (ij : i ≤ j) : ‖v j - v i‖ ≤ 2*C*decay d β i := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ij
  let f (k : ℕ) := v (i+k)
  change ‖f n - f 0‖ ≤ _
  rw [←sum_range_sub f n]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun k _ => step (i+k))).trans
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (shifted_sum h i n) p).trans (by linarith)

/-- Charging removed and inserted points at full price per jump.
No independence of the jump counts is needed. J is their expectation. -/
theorem charge {d β A K C : ℝ} {r J δ : ℕ → ℝ} (h : exp (-(d*β)) ≤ 1/2)
    (ka : 0 ≤ K) (ca : 0 ≤ C) (ha : 0 ≤ A) (n : ℕ)
    (hr : ∀ i < n, 0 < r i)
    (jump : ∀ i < n, J i ≤ C * δ i * A / r i^2)
    (rate : ∀ i < n, δ i ≤ decay d β i) :
    ∑ i ∈ range n, K*r i^2*J i ≤ 2*K*C*A*exp (-(d*β)) := by
  have t (i : ℕ) (hi : i ∈ range n) :
      K*r i^2*J i ≤ K*C*A*decay d β i := by
    obtain b := mem_range.mp hi
    have a := hr i b
    apply (mul_le_mul_of_nonneg_left (jump i b) (by positivity : 0 ≤ K*r i^2)).trans
    rw [show K*r i^2*(C*δ i*A/r i^2) = K*C*A*δ i by field_simp]
    exact mul_le_mul_of_nonneg_left (rate i b) (by positivity)
  apply (sum_le_sum t).trans
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_decay h n) (by positivity : 0 ≤ K*C*A)).trans
    (by linarith)

end SunHu.Scale

