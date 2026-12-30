import Orient.Design.Basic
import LJLow.Taylor

/-! The radial part of the phonon estimate. Factor out the repulsive
power at the actual spacing, then take a divided difference in the exponent.
This keeps the estimate uniform when the two powers are close. -/
noncomputable section
open LJ LJ.Exp Real
namespace Orient.Vib

lemma spacing_le_one {m n : ℝ} (hn : 2 < n) (hm : n < m) :
    Gen.spacing m n ≤ 1 := by
  have z : Gen.Z m ≤ Gen.Z n := by
    apply (Gen.summable_Z (hn.trans hm)).tsum_le_tsum _ (Gen.summable_Z hn)
    intro p
    apply Real.rpow_le_rpow_of_exponent_le _ (neg_le_neg hm.le)
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_triPoint_sq,one_pow,one_mul]
    exact one_le_hexNat p
  exact Real.rpow_le_one (div_nonneg (Gen.Zn_pos (hn.trans hm)).le (Gen.Zn_pos hn).le)
    ((div_le_one (Gen.Zn_pos hn)).mpr z) (by have := sub_pos.mpr hm; positivity)

def mode (r L G p : ℝ) := r ^ (-p) * ((p+2)*L-G)

def lossCoeff (r : ℝ) := (20*log r-3)/r^8

lemma log_lower {r : ℝ} (h : 3 ≤ r^2) : 1/2 ≤ log r := by
  have u := Real.log_le_log (by norm_num) h
  rw [Real.log_pow] at u
  push_cast at u
  linarith [log_three_gt_d9]

lemma mode_nonneg {p r L G : ℝ} (hp : 6 ≤ p) (hr : 0 < r)
    (hg : 0 ≤ G) (hl : G ≤ 4*L) : 0 ≤ mode r L G p := by
  unfold mode
  apply mul_nonneg (by positivity)
  nlinarith

lemma mode_deriv (p L G : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (mode r L G) (r ^ (-p) * (L-log r*((p+2)*L-G))) p := by
  have h := (((hasDerivAt_id' p).neg.const_rpow hr).mul
    ((((hasDerivAt_id' p).add_const 2).mul_const L).sub_const G))
  convert h using 1
  · rfl
  simp only [Pi.neg_apply]
  ring

private lemma mode_slope_aux {p L G t : ℝ} (hp : 6 ≤ p) (ht : 1/2 ≤ t)
    (hg : 0 ≤ G) (hu : 4*L ≤ 3*G) :
    4*(t*((p+2)*L-G)-L) ≤ exp (t*(p-6)) * ((20*t-3)*G) := by
  have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t*(p-6)))
    (mul_nonneg (by linarith : 0 ≤ 20*t-3) hg)
  have a := mul_le_mul_of_nonneg_left hu (show 0 ≤ t*(p+2)-1 by nlinarith)
  have b := mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr hp))
    (show 0 ≤ 20*t-6 by linarith)) hg
  linarith

lemma mode_slope {m n r L G : ℝ} (hm : n < m) (hn : 6 ≤ n) (hr : 0 < r)
    (h : 3 ≤ r^2) (hg : 0 ≤ G) (hu : 4*L ≤ 3*G) :
    -(lossCoeff r * G) * r^2 * (m-n) ≤ 4*(mode r L G m - mode r L G n) := by
  obtain ⟨p,hp,he⟩ := exists_hasDerivAt_eq_slope (mode r L G)
    (fun p => r ^ (-p) * (L-log r*((p+2)*L-G))) hm
    (fun p _ => (mode_deriv p L G hr).continuousAt.continuousWithinAt)
    (fun p _ => mode_deriv p L G hr)
  have u := mul_le_mul_of_nonneg_left (mode_slope_aux (hn.trans hp.1.le) (log_lower h) hg hu)
    (show 0 ≤ r ^ (-p) by positivity)
  rw [← mul_assoc _ (Real.exp _),Real.rpow_def_of_pos hr,← Real.exp_add,
    show log r * -p + log r*(p-6) = log r * -((6:ℕ):ℝ) by push_cast; ring,
    ← Real.rpow_def_of_pos hr (-((6:ℕ):ℝ)),Real.rpow_neg hr.le ((6:ℕ):ℝ),
    Real.rpow_natCast] at u
  rw [← le_div_iff₀ (sub_pos.mpr hm),mul_div_assoc,← he]
  rw [Real.rpow_def_of_pos hr,lossCoeff,
    show -((20*log r-3)/r^8*G)*r^2 = -(r^6)⁻¹*((20*log r-3)*G) by field_simp]
  linarith

/-- Normalization of the directed quadratic form on a rotation orbit. -/
def factor (m n l : ℝ) := m*n*l^(-m)/l^2
def wave (m n l r L G : ℝ) :=
  factor m n l * (mode r L G m - l^(m-n)*mode r L G n) / ((m-n)*r^2)

lemma factor_pos {m n l : ℝ} (hn : 6 ≤ n) (hm : n < m) (hl : 0 < l) :
    0 < factor m n l := by
  have : 0 < n := by linarith
  have : 0 < m := by linarith
  unfold factor
  positivity

lemma wave_lower {m n l r L G : ℝ} (hn : 6 ≤ n) (hm : n < m) (hl : 0 < l) (hl' : l ≤ 1)
    (hr : 0 < r) (hg : 0 ≤ G) (ha : G ≤ 4*L) :
    factor m n l * (mode r L G m - mode r L G n) / ((m-n)*r^2) ≤ wave m n l r L G := by
  have := sub_pos.mpr hm
  have u := mul_le_of_le_one_left (mode_nonneg hn hr hg ha)
    (Real.rpow_le_one hl.le hl' this.le)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left u _)
    (factor_pos hn hm hl).le) (by positivity)

lemma wave_near {m n l L G : ℝ} (hn : 6 ≤ n) (hm : n < m) (hl : 0 < l) (hl' : l ≤ 1)
    (hg : 0 ≤ G) (ha : G ≤ 4*L) :
    factor m n l * G / 4 ≤ wave m n l 1 L G := by
  refine le_trans ?_ (wave_lower hn hm hl hl' one_pos hg ha)
  simp only [mode, Real.one_rpow,one_mul,one_pow,mul_one]
  rw [show (m+2)*L-G-((n+2)*L-G) = L*(m-n) by ring,← mul_assoc,
    mul_div_cancel_right₀ _ (sub_ne_zero.mpr hm.ne')]
  linarith [mul_le_mul_of_nonneg_left ha (factor_pos hn hm hl).le]

lemma wave_far {m n l r L G : ℝ} (hn : 6 ≤ n) (hm : n < m) (hl : 0 < l) (hl' : l ≤ 1)
    (hr : 0 < r) (h : 3 ≤ r^2) (hg : 0 ≤ G) (ha : G ≤ 4*L) (hb : 4*L ≤ 3*G) :
    -factor m n l * (lossCoeff r * G) / 4 ≤ wave m n l r L G := by
  refine le_trans ?_ (wave_lower hn hm hl hl' hr hg ha)
  have := sub_pos.mpr hm
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (mode_slope hm hn hr h hg hb) (factor_pos hn hm hl).le]

lemma wave_upper {m n l r L G : ℝ} (hn : 6 ≤ n) (hm : n < m) (hl : 0 < l)
    (hr : 1 ≤ r) (hg : 0 ≤ G) (ha : G ≤ 4*L) (hb : 4*L ≤ 3*G) :
    wave m n l r L G ≤ factor m n l * (m+2) / (m-n) * (G/r^8) := by
  have hr' : 0 < r := by linarith
  have hd := sub_pos.mpr hm
  have hf := factor_pos hn hm hl
  have u : mode r L G m ≤ r^(-((6:ℕ):ℝ))*((m+2)*G) := by
    apply mul_le_mul_of_nonneg _
      (show (m+2)*L-G ≤ (m+2)*G by nlinarith)
      (by positivity) (by nlinarith)
    exact Real.rpow_le_rpow_of_exponent_le hr (by push_cast; linarith)
  rw [Real.rpow_neg hr'.le,Real.rpow_natCast] at u
  have a := sub_le_self (mode r L G m) (mul_nonneg (Real.rpow_nonneg hl.le (m-n))
    (mode_nonneg hn hr' hg ha))
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (a.trans u) hf.le)
    (show 0 ≤ (m-n)*r^2 by positivity)).trans_eq ?_
  field_simp

end Orient.Vib
