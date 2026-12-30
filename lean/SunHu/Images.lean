import SunHu.Extraction

/-! Noncentral images of the triangular period RΛ. -/
open LJ LJ.Local LJ.Low MeasureTheory Filter Real Set Topology
open scoped Classical
noncomputable section
namespace SunHu.Period

abbrev Shift := {i : ℤ × ℤ // i ≠ 0}
def imageV (p : Powers) (R : ℝ) (v : Plane) :=
  ∑' i : Shift, p.potential ‖v-triPoint R i.val‖

theorem measurable_V (p : Powers) : Measurable p.potential := by
  unfold Powers.potential Gen.V
  fun_prop

theorem image_meas (p : Powers) (R : ℝ) : Measurable (imageV p R) :=
  Measurable.tsum (fun _ => (measurable_V p).comp
    ((measurable_id.sub measurable_const).norm))

theorem image_symm (p : Powers) (R : ℝ) (x y : Plane) :
    imageV p R (x-y) = imageV p R (y-x) := by
  let e : Shift ≃ Shift := (Equiv.neg _).subtypeEquiv (by simp)
  unfold imageV
  rw [←e.tsum_eq]
  apply tsum_congr
  intro i
  have a : triPoint R (e i).val = -triPoint R i.val := by
    simpa [e,triPoint_zero'] using triPoint_sub' R 0 i.val
  rw [a,←norm_neg (x-y- -triPoint R i.val),
    show -(x-y- -triPoint R i.val) = y-x-triPoint R i.val by abel]

def tailConst (p : Powers) := (p.n+p.m)/(p.m-p.n)
theorem tailConst_pos (p : Powers) : 0 < tailConst p := div_pos
  (add_pos p.n_pos p.m_pos) p.gap

theorem tail6 (p : Powers) {t : ℝ} (h : 1 ≤ t) :
    |p.potential t| ≤ tailConst p * (t^6)⁻¹ := by
  have a := zero_lt_one.trans_le h
  have b (u : ℝ) (g : 6 ≤ u) : t^(-u) ≤ (t^6)⁻¹ := by
    have e := rpow_le_rpow_of_exponent_le h (neg_le_neg g)
    rw [rpow_neg a.le (6:ℝ)] at e
    simpa using e
  rw [Powers.potential,Gen.V,abs_div,abs_of_pos p.gap,tailConst,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ p.gap.le
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos p.n_pos,abs_of_pos p.m_pos,
    abs_of_pos (rpow_pos_of_pos a _),abs_of_pos (rpow_pos_of_pos a _),add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (b p.m (p.hn.trans p.hm.le)) p.n_pos.le)
    (mul_le_mul_of_nonneg_left (b p.n p.hn) p.m_pos.le)


theorem image_bound (p : Powers) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 20 ≤ R → ∀ v : Plane, ‖v‖ ≤ 19*R/20 →
      |imageV p R v| ≤ C/R^6 := by
  let f := fun i : Shift => ‖triPoint 1 i.val‖^(-(6:ℝ))
  have sm : Summable f := Gen.summable_Z (by norm_num)
  have pos : 0 ≤ ∑' i, f i := tsum_nonneg (fun _ => by unfold f; positivity)
  have tp := tailConst_pos p
  refine ⟨1+tailConst p*20^6*∑' i, f i,by positivity,?_⟩
  intro R hr v hv
  have rp : 0 < R := by linarith
  let A := tailConst p*20^6/R^6
  have h (i : Shift) : |p.potential ‖v-triPoint R i.val‖| ≤ A*f i := by
    let u := ‖triPoint 1 i.val‖
    have up : 1 ≤ u := norm_triPoint_pos one_pos i.property
    have u0 := zero_lt_one.trans_le up
    have d : R*u/20 ≤ ‖v-triPoint R i.val‖ := by
      have e := norm_le_norm_sub_add (triPoint R i.val) v
      rw [norm_sub_rev,Gen.triPoint_one_norm R rp] at e
      change R*u ≤ _ at e
      nlinarith
    have d1 : 1 ≤ R*u/20 := by nlinarith
    apply (tail6 p (d1.trans d)).trans
    rw [←one_div]
    apply (mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le d1) 6)
        (pow_le_pow_left₀ (zero_le_one.trans d1) d 6)) tp.le).trans
    unfold f A
    rw [rpow_neg (norm_nonneg _)]
    change _ ≤ _ * (u^(6:ℝ))⁻¹
    norm_num
    exact le_of_eq (by field_simp; norm_num)
  apply (Cutoff.dominated (f:=fun i : Shift => p.potential ‖v-triPoint R i.val‖)
    (sm.hasSum.mul_left A) h).2.trans
  unfold A
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end SunHu.Period

