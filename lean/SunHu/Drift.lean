import SunHu.Pressure

/-! Uniform drift (2.12) from exponentially small steps. -/
open Filter Real
noncomputable section
namespace SunHu.Scale

def tolerance (τ : ℝ) (i : ℕ) := τ/4 + τ/8*(1-1/((i:ℝ)+1))

theorem gap (τ : ℝ) (i : ℕ) :
    tolerance τ (i+1) - tolerance τ i = τ/(8*((i:ℝ)+1)*(i+2)) := by
  unfold tolerance
  rw [Nat.cast_add,Nat.cast_one,add_assoc (i:ℝ) 1 1,one_add_one_eq_two]
  field_simp
  ring

theorem index_le {β B : ℝ} (b : 2 ≤ B) (hb : 1 ≤ β) (i : ℕ) :
    (i:ℝ)+2 ≤ size β B i := by
  have e : (i:ℝ)+1 ≤ B^i := by
    induction i with
    | zero => norm_num
    | succ i ih =>
      rw [pow_succ,Nat.cast_succ]
      nlinarith [Nat.cast_nonneg (α:=ℝ) i]
  have f : 1 ≤ (⌈β^2⌉₊:ℝ) := by nlinarith [Nat.le_ceil (β^2)]
  have y := le_mul_of_one_le_left
    (show 0 ≤ B^i by have : 0 < B := (by linarith); positivity) f
  unfold size R
  linarith

theorem uniform {B C d m τ c lam : ℝ} (b : 2 ≤ B) (hc : 0 < C) (hd : 0 < d)
    (hm : 0 < m) (ht : 0 < τ) (hp : 0 < c) (hl : 0 < lam) :
    ∀ᶠ β : ℝ in atTop, ∀ v : ℕ → ℝ, (∀ i, m ≤ v i) →
      (∀ i, |v (i+1)-v i| ≤ C*decay d β i) → ∀ i j : ℕ, i < j →
        |v i / v j - 1| ≤ c*(tolerance τ (i+1)-tolerance τ i) ∧
        R β B i * |v i - v j| ≤ lam := by
  let u := min lam (m*c*τ/8)
  have hu : 0 < u := by unfold u; positivity
  have b' : 1 ≤ B := by linarith
  filter_upwards [half hd,eventually_ge_atTop 1,absorb_poly b'
    (show 0 < 2*C/u by positivity) hd 2] with t h p a v hv e i j le
  have r := drift (β:=t) (d:=d) h hc.le v (by simpa only [Real.norm_eq_abs] using e) le.le
  rw [Real.norm_eq_abs,abs_sub_comm] at r
  have f := a i
  rw [div_mul_eq_mul_div,div_le_iff₀ hu] at f
  have z : size t B i^2 * |v i-v j| ≤ u := by
    apply (mul_le_mul_of_nonneg_left r (sq_nonneg _)).trans
    rw [decay,neg_mul,exp_neg,←mul_assoc,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith
  have is := index_le b p i
  have lo := size_ge b' p i
  constructor
  · have q := hm.trans_le (hv j)
    rw [div_sub_one q.ne',abs_div,abs_of_pos q,gap,←mul_div_assoc,
      div_le_div_iff₀ q (by positivity)]
    have f : ((i:ℝ)+1)*(i+2) ≤ size t B i^2 := by
      rw [sq]
      exact mul_le_mul (by linarith) is (by positivity) (by linarith)
    have k := mul_le_mul_of_nonneg_left (hv j) (mul_pos hp ht).le
    linarith [mul_le_mul_of_nonneg_right f (abs_nonneg (v i-v j)),min_le_right lam (m*c*τ/8)]
  · have f : R t B i ≤ size t B i^2 := by
      have a : R t B i ≤ size t B i := by unfold size; linarith
      nlinarith
    exact (mul_le_mul_of_nonneg_right f (abs_nonneg _)).trans (z.trans (min_le_left _ _))

end SunHu.Scale

