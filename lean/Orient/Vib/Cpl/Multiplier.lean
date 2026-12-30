import Orient.External

/-! A weighted square estimate for the cutoff error in Appendix B.
Resolve a displacement into differences of successive block averages.
The coefficient need only have a spatially averaged 26th moment. No
independence of the coefficients and the displacements is required. -/
noncomputable section
open Finset
namespace Orient.Vib.Cpl

lemma geometric {q : ℝ} (h : 0 ≤ q) (hq : q ≤ 4/5) (n : ℕ) :
    ∑ i ∈ range n, q^i ≤ 5 := by
  have hn : 0 ≤ ∑ i ∈ range n, q^i := by positivity
  nlinarith [geom_sum_mul_neg q n, pow_nonneg h n]

private lemma split_square {b : ℝ} (hb : 0 < b) (h x : ℝ) :
    h*x^2 ≤ b*x^2 + (1/b)^12*(h^26+x^4) := by
  rcases le_total h b with e|e
  · exact (mul_le_mul_of_nonneg_right e (sq_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))
  have hp := hb.trans_le e
  have w : h*x^2 ≤ (1/b)^12*(h^26+x^4) := by
    rw [one_div,inv_pow,le_inv_mul_iff₀ (by positivity)]
    calc
      _ ≤ h^12 * (h*x^2) := by gcongr
      _ ≤ h^26 + x^4 := by nlinarith only [sq_nonneg (h^13-x^2),sq_nonneg (h^13+x^2)]
  exact w.trans (le_add_of_nonneg_left (by positivity))

private lemma weighted_cs (N : ℕ) (x : ℕ → ℝ) :
    (∑ l ∈ range N, x l)^2 ≤ 5 * ∑ l ∈ range N, (5/4:ℝ)^l*(x l)^2 := by
  let S := ∑ l ∈ range N, x l
  have e := sum_nonneg (s := range N) (fun l _ =>
    show 0 ≤ 25*((5/4:ℝ)^l*(x l)^2) - 10*S*x l + (4/5:ℝ)^l*S^2 from by
      have a : (4/5:ℝ)^l * (5/4:ℝ)^l = 1 := by rw [← mul_pow]; norm_num
      nlinarith only [mul_nonneg (by positivity : 0 ≤ (4/5:ℝ)^l)
        (sq_nonneg (5*(5/4:ℝ)^l*x l-S)),congrArg (fun t => t*(5/4:ℝ)^l*(x l)^2) a,
        congrArg (fun t => t*x l*S) a])
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← sum_mul] at e
  change S^2 ≤ _
  change 0 ≤ 25*_ - 10*S*S + _*S^2 at e
  linarith [mul_le_mul_of_nonneg_right (geometric (q := 4/5) (by norm_num) le_rfl N)
    (sq_nonneg S)]

private lemma weighted_split {a : ℝ} (ha : 0 < a) (h x : ℝ) (l : ℕ) :
    (5/4:ℝ)^l*(h*x^2) ≤ a*(25/16:ℝ)^l*x^2 + (1/a)^12*(4/5:ℝ)^l*(h^26+x^4) := by
  have w := mul_le_mul_of_nonneg_left (split_square
    (mul_pos ha (by positivity : 0 < (5/4:ℝ)^l)) h x) (by positivity : 0 ≤ (5/4:ℝ)^l)
  refine w.trans ?_
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [show (25/16:ℝ) = 5/4*(5/4) by norm_num,mul_pow]; ring
  rw [← mul_assoc,one_div,mul_inv,mul_pow,← inv_pow,pow_right_comm _ l 12,
    mul_left_comm,← mul_pow,one_div]
  gcongr
  norm_num

variable {n : ℕ}

def fourths (N : ℕ) (D : ℕ → Fin n → ℝ) :=
  ∑ l ∈ range N, (4/5:ℝ)^l * ∑ i, (D l i)^4

/-- `D l` corresponds to blocks of side `r / 2^l`. In the massive case
`y² = m r`; the mixed bound for `D` is the geometric mean of the
Poincaré bound and the trivial bound by the total square. -/
theorem multiplier {a B : ℝ} (ha : 0 < a) (hb : 0 ≤ B) (N : ℕ)
    (H W : Fin n → ℝ) (D : ℕ → Fin n → ℝ) (hp : ∀ i, 0 ≤ H i)
    (expand : ∀ i, W i = ∑ l ∈ range N, D l i)
    (detail : ∀ l ∈ range N, ∑ i, (D l i)^2 ≤ (1/2:ℝ)^l * B) :
    ∑ i, H i*(W i)^2 ≤ 25*a*B +
      5*(1/a)^12*(5*(∑ i, (H i)^26) + fourths N D) := by
  have e := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (weighted_cs N (fun l => D l i)) (hp i)
  have ex (i) : H i * (5 * ∑ l ∈ range N, (5/4:ℝ)^l * (D l i)^2) =
      5 * ∑ l ∈ range N, (5/4:ℝ)^l * (H i * (D l i)^2) := by
    rw [mul_left_comm,mul_sum]
    simp_rw [mul_left_comm (H i) ((5/4:ℝ)^_)]
  simp_rw [← expand,ex] at e
  rw [← mul_sum,sum_comm (s := univ)] at e
  refine e.trans ?_
  have bound (l) (hl : l ∈ range N) :
      ∑ i, (5/4:ℝ)^l*(H i*(D l i)^2) ≤
      (25/32:ℝ)^l*(a*B) + (1/a)^12*((4/5:ℝ)^l*(∑ i, (H i)^26) +
        (4/5:ℝ)^l*∑ i, (D l i)^4) := by
    refine (sum_le_sum fun i _ => weighted_split ha (H i) (D l i) l).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib]
    apply add_le_add
    · refine (mul_le_mul_of_nonneg_left (detail l hl) (by positivity)).trans_eq ?_
      rw [show (25/32:ℝ) = 25/16*(1/2) by norm_num,mul_pow]; ring
    exact le_of_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum bound) (by norm_num : (0:ℝ) ≤ 5)).trans ?_
  rw [sum_add_distrib,← sum_mul,← mul_sum,sum_add_distrib,← sum_mul]
  unfold fourths
  have u := geometric (q := 25/32) (by norm_num) (by norm_num) N
  have v := geometric (q := 4/5) (by norm_num) le_rfl N
  rw [mul_add]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u
      (by positivity : 0 ≤ a*B)) (by norm_num : (0:ℝ) ≤ 5)).trans_eq (by ring)
  rw [← mul_assoc]
  gcongr

end Orient.Vib.Cpl
