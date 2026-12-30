import Orient.Vib.Gra.Average

/-! Compactly supported Lipschitz averaging weights. The same index set
can contain both supports, including arbitrary extra zero entries. -/
noncomputable section
open LJ Real Finset
namespace Orient.Vib.FrameAverage

variable {ι : Type} [Fintype ι]

def hat (x : Plane) (r : ℝ) (z : Plane) := max 0 (r-dist x z)

lemma hat_range (x z : Plane) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ hat x r z ∧ hat x r z ≤ r :=
  ⟨le_max_left _ _,max_le hr (sub_le_self _ dist_nonneg)⟩

lemma hat_gap (x y z : Plane) (r s : ℝ) :
    |hat x r z-hat y s z| ≤ |r-s| + dist x y := by
  have e := abs_le.mp (le_refl |r-s|)
  have u := dist_triangle x y z
  have v := dist_triangle y x z
  rw [dist_comm y x] at v
  have w := dist_nonneg (x := x) (y := y)
  unfold hat
  rw [abs_le]
  rcases le_total 0 (r-dist x z) with a|a <;>
    rcases le_total 0 (s-dist y z) with b|b <;>
    simp only [max_eq_right a,max_eq_right b,max_eq_left a,max_eq_left b] <;>
    constructor <;> linarith [abs_nonneg (r-s)]

def normalize (w : ι → ℝ) (i) := w i/(∑ j, w j)

lemma normalized {w : ι → ℝ} (p : 0 < ∑ i, w i) : ∑ i, normalize w i = 1 := by
  unfold normalize
  rw [← sum_div,div_self p.ne']

lemma normalized_sq {w : ι → ℝ} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (pos : ∀ i, 0 ≤ w i) (upper : ∀ i, w i ≤ r) (lower : c*r^3 ≤ ∑ i, w i) :
    (∑ i, normalize w i ^ 2)*r^2 ≤ c⁻¹ := by
  have p := (show 0 < c*r^3 by positivity).trans_le lower
  have a := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_right (upper i) (pos i)
  simp only [← pow_two,← mul_sum] at a
  simp only [normalize,div_pow,← sum_div]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),le_inv_mul_iff₀ hc]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right a (sq_nonneg r)) hc.le) ?_
  linarith only [mul_le_mul_of_nonneg_right lower p.le]

lemma normalized_change {w z : ι → ℝ} {r c B D : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hb : 0 < B) (hd : 0 ≤ D) (card : Fintype.card ι ≤ B*r^2)
    (p : c*r^3 ≤ ∑ i, w i) (q : c*r^3 ≤ ∑ i, z i)
    (bound : ∀ i, |z i| ≤ r) (gap : ∀ i, |w i-z i| ≤ D) (i : ι) :
    |normalize w i-normalize z i| * r^3 ≤ D/c + D*B/c^2 := by
  let W := ∑ j, w j
  let Z := ∑ j, z j
  have wp : 0 < W := lt_of_lt_of_le (by positivity) p
  have zp : 0 < Z := lt_of_lt_of_le (by positivity) q
  have h : |Z-W| ≤ B*r^2*D := by
    rw [abs_sub_comm]
    unfold W Z
    rw [← sum_sub_distrib]
    have a := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun j _ => gap j)
    rw [sum_const,card_univ,nsmul_eq_mul] at a
    exact a.trans (mul_le_mul_of_nonneg_right card hd)
  have e : normalize w i-normalize z i =
      (w i-z i)/W + z i*(Z-W)/(W*Z) := by
    change w i/W-z i/Z = _
    field_simp
    ring
  rw [e]
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity : 0 ≤ r^3)).trans
  rw [add_mul,abs_div,abs_div,abs_mul,abs_of_pos wp,abs_of_pos (mul_pos wp zp)]
  apply add_le_add
  · rw [div_mul_eq_mul_div,div_le_div_iff₀ wp hc]
    linarith only [mul_le_mul_of_nonneg_left p hd,
      mul_le_mul_of_nonneg_right (gap i) (show 0 ≤ r^3*c by positivity)]
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (mul_pos wp zp) (by positivity)]
  have d := mul_le_mul (bound i) h (abs_nonneg _) hr.le
  have k : (c*r^3)*(c*r^3) ≤ W*Z := mul_le_mul p q (by positivity) wp.le
  linarith only [mul_le_mul_of_nonneg_right d (show 0 ≤ r^3*c^2 by positivity),
    mul_le_mul_of_nonneg_left k (mul_nonneg hd hb.le)]

lemma normalized_diff_sq {w z : ι → ℝ} {r c B D : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hb : 0 < B) (hd : 0 ≤ D) (card : Fintype.card ι ≤ B*r^2)
    (p : c*r^3 ≤ ∑ i, w i) (q : c*r^3 ≤ ∑ i, z i)
    (bound : ∀ i, |z i| ≤ r) (gap : ∀ i, |w i-z i| ≤ D) :
    (∑ i, (normalize w i-normalize z i)^2)*r^4 ≤ B*(D/c + D*B/c^2)^2 := by
  have h := sum_le_sum (s := univ) fun i _ => pow_le_pow_left₀ (by positivity)
    (normalized_change hr hc hb hd card p q bound gap i) 2
  simp only [mul_pow (|_| : ℝ),sq_abs,← sum_mul,sum_const,card_univ,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  linarith only [h,mul_le_mul_of_nonneg_right card (sq_nonneg (D/c+D*B/c^2))]

def hatKernel {u : ι → Plane} {v : Plane} {r c C : ℝ} (x : Plane) (sites : ι → Plane)
    (hr : 0 < r) (hc : 0 < c) (size : c⁻¹ ≤ C) (small : C*error u v ≤ r^2/4)
    (mass : c*r^3 ≤ ∑ i, hat x r (sites i)) : Kernel u v r C where
  w := normalize (fun i => hat x r (sites i))
  mass := normalized (lt_of_lt_of_le (by positivity) mass)
  square := (normalized_sq hr hc (fun i => (hat_range x (sites i) hr.le).1)
    (fun i => (hat_range x (sites i) hr.le).2) mass).trans size
  small := small

end Orient.Vib.FrameAverage
