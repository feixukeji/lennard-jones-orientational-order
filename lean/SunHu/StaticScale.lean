import SunHu.StaticTouch

/-! Two fixed auxiliary temperatures in the compression variable t.
All scale changes below are for the original real-exponent potential. -/
open LJ LJ.Low LJ.LowStatement Filter Topology Real Finset
noncomputable section
namespace SunHu.Thermal

def dilate {k : ℕ} (d : ℝ) (x : Fin k → Plane) := fun i => d • x i

variable {p : Powers} {t T s d a : ℝ} {k : ℕ}

theorem dilate_mul (d a : ℝ) (x : Fin k → Plane) :
    dilate d (dilate a x) = dilate (d*a) x := by
  ext i j
  rw [dilate,dilate,dilate,mul_smul]

theorem dilate_ratio (hd : 0 < d) (a : ℝ) (x : Fin k → Plane) :
    dilate (a/d) (dilate d x) = dilate a x := by rw [dilate_mul,div_mul_cancel₀ _ hd.ne']

theorem dilate_cancel (hd : 0 < d) (x : Fin k → Plane) :
    dilate d (dilate d⁻¹ x) = x := by rw [dilate_mul,mul_inv_cancel₀ hd.ne']; funext i;exact one_smul ℝ _

theorem dilate_inj (hd : 0 < d) {x : Fin k → Plane} (i : Function.Injective x) :
    Function.Injective (dilate d x) :=
  (smul_right_injective Plane hd.ne').comp i

theorem dilate_inside (hd : 0 < d) {L : ℝ} {x : Fin k → Plane}
    (m : ∀ i, x i ∈ squareBox L) : ∀ i, dilate d x i ∈ squareBox (d*L) := by
  intro i j
  simp only [dilate,PiLp.smul_apply,smul_eq_mul,Set.mem_Icc]
  exact ⟨mul_nonneg hd.le (m i j).1,mul_le_mul_of_nonneg_left (m i j).2 hd.le⟩

def stretch (p : Powers) (t : ℝ) := t ^ (-p.n⁻¹)
def amp (p : Powers) (t : ℝ) := t ^ (p.m/p.n-1)-1
def coeff (p : Powers) (t T : ℝ) := t*amp p t/(T*amp p T)
def left (p : Powers) (t T : ℝ) := t-coeff p t T*T
def rho (p : Powers) (t : ℝ) := density (p.ell t)
def U (p : Powers) (t : ℝ) (x : Fin k → Plane) :=
  Gen.energy p.m p.n (dilate (stretch p t)⁻¹ x)-p.e*k

theorem sp (p : Powers) (h : 0 < t) : 0 < stretch p t := rpow_pos_of_pos h _
theorem amp_pos (p : Powers) (h : 1 < t) : 0 < amp p t :=
  sub_pos.mpr (one_lt_rpow h (sub_pos.mpr p.rho))
theorem amp_mono (p : Powers) (h : 0 < t) (b : t ≤ T) : amp p t ≤ amp p T :=
  sub_le_sub_right (rpow_le_rpow h.le b (sub_nonneg.mpr p.rho.le)) _
theorem stretch_le (p : Powers) (h : 0 < t) (b : t ≤ T) :
    stretch p T ≤ stretch p t :=
  rpow_le_rpow_of_nonpos h b (neg_nonpos.mpr (inv_nonneg.mpr p.n_pos.le))
theorem stretch_one (p : Powers) : stretch p 1 = 1 := one_rpow _
theorem rho_pos (p : Powers) (h : 0 < t) : 0 < rho p t := density_pos (p.ell_pos h)

theorem cp (p : Powers) (h : 1 < t) (b : 1 < T) : 0 < coeff p t T :=
  div_pos (mul_pos (zero_lt_one.trans h) (amp_pos p h))
    (mul_pos (zero_lt_one.trans b) (amp_pos p b))

theorem split (p : Powers) (_h : 0 < t) (b : 1 < T) :
    coeff p t T * (T*amp p T) = t*amp p t := by
  exact div_mul_cancel₀ _ (mul_pos (zero_lt_one.trans b) (amp_pos p b)).ne'

theorem positive_share (p : Powers) (h : 1 < t) (a : t ≤ s) :
    1/2 ≤ left p t (s^2) := by
  have e := h.trans_le a
  have z : 1 < s^2 := one_lt_pow₀ e two_ne_zero
  have k : 2*amp p t ≤ amp p (s^2) := by
    have v := amp_mono p (zero_lt_one.trans h) a
    unfold amp at *
    rw [←rpow_natCast_mul (zero_lt_one.trans e).le, mul_comm ((2:ℕ):ℝ), rpow_mul_natCast
      (zero_lt_one.trans e).le]
    nlinarith [sq_nonneg (s ^ (p.m/p.n-1)-1)]
  have d := split p (zero_lt_one.trans h) z
  unfold left
  apply le_of_mul_le_mul_right _ (amp_pos p z)
  linarith [mul_le_mul_of_nonneg_left k (zero_lt_one.trans h).le,
    mul_le_mul_of_nonneg_right h.le (amp_pos p z).le]

theorem negative_share (p : Powers) (h : 1 < T) (a : T ≤ t) :
    left p t T ≤ 0 := by
  have v := (zero_lt_one.trans h).trans_le a
  unfold left
  apply le_of_mul_le_mul_right _ (amp_pos p h)
  linarith [split p v h,mul_le_mul_of_nonneg_left (amp_mono p (zero_lt_one.trans h) a) v.le]

theorem amp_pow (p : Powers) (h : 0 < t) : t ^ (p.m/p.n) = t*amp p t+t := by
  rw [amp,rpow_sub_one h.ne']
  field_simp
  ring

theorem lat_split (p : Powers) (h : 0 < t) (b : 1 < T) :
    p.lat t = coeff p t T*p.lat T + left p t T*p.e := by
  rw [Powers.lat,Powers.lat,amp_pow p h,amp_pow p (zero_lt_one.trans b),
    abs_of_neg p.e_neg,left]
  have g := p.gap
  field_simp
  linear_combination -p.e*p.n * (split p h b).symm

theorem g_split (p : Powers) (h : 0 < t) (b : 1 < T) :
    p.g t = coeff p t T*p.g T := by
  have e := split p h b
  unfold Powers.g Powers.slope
  unfold amp at e
  have g := p.gap
  field_simp
  linear_combination -p.n*|p.e| *p.m * e


theorem potential_split (p : Powers) (h : 0 < t) (b : 1 < T) {r : ℝ} (u : 0 ≤ r) :
    p.potential (stretch p t*r) = coeff p t T*p.potential (stretch p T*r) +
      left p t T*p.potential r := by
  have d (x : ℝ) (hp : 0 < x) :
      p.potential (stretch p x*r) =
        (p.n*((x*amp p x+x)*r ^ (-p.m))-p.m*(x*r ^ (-p.n)))/(p.m-p.n) := by
    have v := p.n_pos
    rw [Powers.potential,Gen.V,mul_rpow (sp p hp).le u,mul_rpow (sp p hp).le u,stretch,
      ←rpow_mul hp.le,←rpow_mul hp.le,neg_mul_neg,neg_mul_neg,inv_mul_cancel₀ v.ne',
      rpow_one,←div_eq_inv_mul,amp_pow p hp]
  rw [d _ h,d _ (zero_lt_one.trans b),left,Powers.potential,Gen.V]
  have g := p.gap
  field_simp
  linear_combination -p.n*r ^ (-p.m)*(split p h b)

theorem energy_split (p : Powers) (h : 0 < t) (b : 1 < T) (x : Fin k → Plane) :
    Gen.energy p.m p.n (dilate (stretch p t) x) =
      coeff p t T * Gen.energy p.m p.n (dilate (stretch p T) x) +
        left p t T * Gen.energy p.m p.n x := by
  unfold Gen.energy
  simp only [mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [dilate,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (sp p h),
    abs_of_pos (sp p (zero_lt_one.trans b))]
  exact potential_split p h b (norm_nonneg _)

theorem rho_scale (p : Powers) (h : 0 < t) (b : 0 < T) :
    rho p T*(stretch p T/stretch p t)^2 = rho p t := by
  have k := sp p b
  have r := sp p h
  have e := p.a_pos
  have v : 0 < √3 := by positivity
  change (√3/2*(p.a*stretch p T)^2)⁻¹*_ = (√3/2*(p.a*stretch p t)^2)⁻¹
  field_simp

end SunHu.Thermal
