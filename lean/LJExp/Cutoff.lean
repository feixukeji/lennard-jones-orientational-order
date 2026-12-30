import LJExp.Lower
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# The logarithmic cutoff

`λ_R(x) = χ(2 - log(1 + |x|²) / R)`, with a smooth `χ`, `χ = 0` on `(-∞, 0]` and `χ = 1` on
`[1, ∞)`.  With `b_R(x) = (1 + |x|²)⁻¹` for `log(1 + |x|²) ≤ 2R` and `b_R(x) = 0` otherwise,
`(λ(x) - λ(y))² ≤ C R⁻² |x - y|² (b(x) + b(y))` and `|∇λ|² ≤ C R⁻² b`.
-/

open Set Filter Topology

namespace LJ.Exp

open LJ LJ.Local

/-- `log (1 + |x|²)`. -/
noncomputable def lg (x : Plane) : ℝ := Real.log (1 + ‖x‖ ^ 2)

/-- The cutoff. -/
noncomputable def lam (R : ℝ) (x : Plane) : ℝ := Real.smoothTransition (2 - lg x / R)

/-- `(1 + |x|²)⁻¹`. -/
noncomputable def ia (x : Plane) : ℝ := (1 + ‖x‖ ^ 2)⁻¹

open Classical in
/-- `(1 + |x|²)⁻¹` on the support of the cutoff. -/
noncomputable def bb (R : ℝ) (x : Plane) : ℝ := if lg x ≤ 2 * R then ia x else 0

lemma ia_pos (x : Plane) : 0 < ia x := by unfold ia; positivity

lemma ia_le_one (x : Plane) : ia x ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖x‖])

lemma bb_nonneg (R : ℝ) (x : Plane) : 0 ≤ bb R x := by
  unfold bb; split_ifs
  · exact (ia_pos x).le
  · exact le_rfl

lemma continuous_lg : Continuous lg := by
  unfold lg
  exact (continuous_const.add (continuous_norm.pow 2)).log fun x =>
    (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne'

lemma continuous_ia : Continuous ia := by
  unfold ia
  exact (continuous_const.add (continuous_norm.pow 2)).inv₀ fun x =>
    (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne'

lemma measurable_bb (R : ℝ) : Measurable (bb R) :=
  Measurable.ite (measurableSet_le continuous_lg.measurable measurable_const)
    continuous_ia.measurable measurable_const

lemma lam_nonneg (R : ℝ) (x : Plane) : 0 ≤ lam R x := Real.smoothTransition.nonneg _

lemma lam_le_one (R : ℝ) (x : Plane) : lam R x ≤ 1 := Real.smoothTransition.le_one _

lemma lam_eq_one {R : ℝ} (hR : 0 < R) {x : Plane} (h : lg x ≤ R) : lam R x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have := (div_le_one hR).mpr h
  linarith

lemma lam_eq_zero {R : ℝ} (hR : 0 < R) {x : Plane} (h : 2 * R ≤ lg x) : lam R x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have := (le_div_iff₀ hR).mpr h
  linarith

lemma contDiff_lam (R : ℝ) : ContDiff ℝ 1 (lam R) := by
  have h1 : ContDiff ℝ 1 lg := by
    unfold lg
    exact (contDiff_const.add (contDiff_norm_sq ℝ)).log fun x =>
      (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne'
  have h2 : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  exact h2.comp (contDiff_const.sub (h1.div_const R))

/-- The transition function is Lipschitz. -/
lemma exists_lip : ∃ K : ℝ, 0 < K ∧ ∀ s t : ℝ,
    |Real.smoothTransition s - Real.smoothTransition t| ≤ K * |s - t| := by
  have hc : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hc.continuous_deriv le_rfl).continuousOn
  have hb : ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ max K 1 := by
    intro t
    by_cases h0 : t < 0
    · have : deriv Real.smoothTransition t = 0 := by
        have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds h0] with u hu
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hu)
        rw [h.deriv_eq, deriv_const]
      rw [this, norm_zero]; positivity
    · by_cases h1 : 1 < t
      · have : deriv Real.smoothTransition t = 0 := by
          have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
            filter_upwards [Ioi_mem_nhds h1] with u hu
            exact Real.smoothTransition.one_of_one_le (le_of_lt hu)
          rw [h.deriv_eq, deriv_const]
        rw [this, norm_zero]; positivity
      · exact (hK t ⟨not_lt.mp h0, not_lt.mp h1⟩).trans (le_max_left _ _)
  refine ⟨max K 1, by positivity, fun s t => ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
    (fun x _ => hc.differentiable (by norm_num) x) (fun x _ => hb x) convex_univ
    (mem_univ t) (mem_univ s)
  simpa [Real.norm_eq_abs] using h

/-! ### Differences of the logarithm -/

lemma sqrt_lip (x y : Plane) : √(1 + ‖x‖ ^ 2) - √(1 + ‖y‖ ^ 2) ≤ ‖x - y‖ := by
  set p := √(1 + ‖x‖ ^ 2) with hp
  set q := √(1 + ‖y‖ ^ 2) with hq
  have p2 : p ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have q2 : q ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
  have p0 : 0 < p := Real.sqrt_pos.mpr (by positivity)
  have q0 : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  have px : ‖x‖ ≤ p := by nlinarith
  have qy : ‖y‖ ≤ q := by nlinarith
  have h1 := norm_sub_norm_le x y
  have h2 := norm_nonneg (x - y)
  by_contra hlt
  rw [not_le] at hlt
  have h3 : ‖x - y‖ * (p + q) < (p - q) * (p + q) := mul_lt_mul_of_pos_right hlt (by linarith)
  have h4 : (p - q) * (p + q) = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) := by nlinarith
  have h5 : (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) ≤ ‖x - y‖ * (‖x‖ + ‖y‖) :=
    mul_le_mul_of_nonneg_right h1 (by linarith)
  have h6 : ‖x - y‖ * (‖x‖ + ‖y‖) ≤ ‖x - y‖ * (p + q) :=
    mul_le_mul_of_nonneg_left (by linarith) h2
  linarith

lemma lg_sub_le (x y : Plane) : lg x - lg y ≤ 2 * ‖x - y‖ * (√(1 + ‖y‖ ^ 2))⁻¹ := by
  have a0 : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  have b0 : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by positivity
  have p0 : 0 < √(1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr a0
  have q0 : 0 < √(1 + ‖y‖ ^ 2) := Real.sqrt_pos.mpr b0
  have h1 : lg x = 2 * Real.log √(1 + ‖x‖ ^ 2) := by rw [Real.log_sqrt a0.le]; unfold lg; ring
  have h2 : lg y = 2 * Real.log √(1 + ‖y‖ ^ 2) := by rw [Real.log_sqrt b0.le]; unfold lg; ring
  have h3 := Real.log_le_sub_one_of_pos (div_pos p0 q0)
  rw [Real.log_div p0.ne' q0.ne'] at h3
  have h4 : √(1 + ‖x‖ ^ 2) / √(1 + ‖y‖ ^ 2) - 1 ≤ ‖x - y‖ * (√(1 + ‖y‖ ^ 2))⁻¹ := by
    have e : √(1 + ‖x‖ ^ 2) / √(1 + ‖y‖ ^ 2) - 1 =
        (√(1 + ‖x‖ ^ 2) - √(1 + ‖y‖ ^ 2)) * (√(1 + ‖y‖ ^ 2))⁻¹ := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (sqrt_lip x y) (by positivity)
  rw [h1, h2]; linarith

lemma sq_inv_sqrt (x : Plane) : ((√(1 + ‖x‖ ^ 2))⁻¹) ^ 2 = ia x := by
  rw [inv_pow, Real.sq_sqrt (by positivity)]; rfl

lemma lg_sq (x y : Plane) : (lg x - lg y) ^ 2 ≤ 4 * ‖x - y‖ ^ 2 * (ia x + ia y) := by
  have h1 := lg_sub_le x y
  have h2 := lg_sub_le y x
  rw [norm_sub_rev] at h2
  have a := (ia_pos x).le
  have b := (ia_pos y).le
  have hs : 0 ≤ 4 * ‖x - y‖ ^ 2 := by positivity
  rcases le_total (lg y) (lg x) with h | h
  · have h3 := pow_le_pow_left₀ (sub_nonneg.mpr h) h1 2
    rw [mul_pow, mul_pow, sq_inv_sqrt] at h3
    nlinarith [mul_nonneg hs a]
  · have h3 := pow_le_pow_left₀ (sub_nonneg.mpr h) h2 2
    rw [mul_pow, mul_pow, sq_inv_sqrt] at h3
    nlinarith [mul_nonneg hs b]

lemma ia_eq_exp (x : Plane) : ia x = Real.exp (-lg x) := by
  unfold ia lg
  rw [Real.exp_neg, Real.exp_log (by positivity)]

/-- The differences of the cutoff. -/
lemma lam_sq {K : ℝ} (hK : 0 < K)
    (hlip : ∀ s t : ℝ, |Real.smoothTransition s - Real.smoothTransition t| ≤ K * |s - t|)
    {R : ℝ} (hR : 0 < R) (x y : Plane) :
    (lam R x - lam R y) ^ 2 ≤ 8 * (K / R) ^ 2 * ‖x - y‖ ^ 2 * (bb R x + bb R y) := by
  have hc : 0 ≤ (K / R) ^ 2 * ‖x - y‖ ^ 2 := by positivity
  have h0 : (lam R x - lam R y) ^ 2 ≤ 4 * (K / R) ^ 2 * ‖x - y‖ ^ 2 * (ia x + ia y) := by
    have h1 := hlip (2 - lg x / R) (2 - lg y / R)
    have e : 2 - lg x / R - (2 - lg y / R) = -((lg x - lg y) / R) := by ring
    rw [e, abs_neg, abs_div, abs_of_pos hR] at h1
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    change (lam R x - lam R y) ^ 2 ≤ _ at h2
    have h3 : (K * (|lg x - lg y| / R)) ^ 2 = (K / R) ^ 2 * (lg x - lg y) ^ 2 := by
      rw [mul_pow, div_pow, sq_abs, div_pow]; ring
    rw [h3] at h2
    have h4 := mul_le_mul_of_nonneg_left (lg_sq x y) (sq_nonneg (K / R))
    linarith
  have a := (ia_pos x).le
  have b := (ia_pos y).le
  by_cases hx : lg x ≤ 2 * R
  · by_cases hy : lg y ≤ 2 * R
    · rw [bb, bb, if_pos hx, if_pos hy]
      nlinarith [mul_nonneg hc a, mul_nonneg hc b]
    · rw [bb, bb, if_pos hx, if_neg hy]
      have h1 : ia y ≤ ia x := by
        rw [ia_eq_exp, ia_eq_exp]; exact Real.exp_le_exp.mpr (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left h1 hc]
  · by_cases hy : lg y ≤ 2 * R
    · rw [bb, bb, if_neg hx, if_pos hy]
      have h1 : ia x ≤ ia y := by
        rw [ia_eq_exp, ia_eq_exp]; exact Real.exp_le_exp.mpr (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left h1 hc]
    · rw [lam_eq_zero hR (not_le.mp hx).le, lam_eq_zero hR (not_le.mp hy).le]
      have := bb_nonneg R x
      have := bb_nonneg R y
      rw [sub_self, zero_pow two_ne_zero]
      positivity

lemma bb_le_one (R : ℝ) (x : Plane) : bb R x ≤ 1 := by
  unfold bb; split_ifs
  · exact ia_le_one x
  · exact zero_le_one

lemma lam_lip {K : ℝ} (hK : 0 < K)
    (hlip : ∀ s t : ℝ, |Real.smoothTransition s - Real.smoothTransition t| ≤ K * |s - t|)
    {R : ℝ} (hR : 0 < R) (x y : Plane) : |lam R x - lam R y| ≤ 4 * (K / R) * ‖x - y‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  refine (lam_sq hK hlip hR x y).trans ?_
  have h1 := bb_le_one R x
  have h2 := bb_le_one R y
  have hc : 0 ≤ (K / R) ^ 2 * ‖x - y‖ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc]

/-- The gradient of the cutoff. -/
lemma fderiv_lam_sq {K : ℝ} (hK : 0 < K)
    (hlip : ∀ s t : ℝ, |Real.smoothTransition s - Real.smoothTransition t| ≤ K * |s - t|)
    {R : ℝ} (hR : 0 < R) (x : Plane) :
    ‖fderiv ℝ (lam R) x‖ ^ 2 ≤ 24 * (K / R) ^ 2 * bb R x := by
  have hd : HasFDerivAt (lam R) (fderiv ℝ (lam R) x) x :=
    ((contDiff_lam R).differentiable (by norm_num) x).hasFDerivAt
  by_cases hx : lg x < 2 * R
  · have hbx : bb R x = ia x := by rw [bb, if_pos hx.le]
    rw [hbx]
    have hia := ia_pos x
    set c := 24 * (K / R) ^ 2 * ia x with hc
    have hc0 : 0 ≤ c := by positivity
    have h1 : ‖fderiv ℝ (lam R) x‖ ≤ √c := by
      refine hd.le_of_lip' (Real.sqrt_nonneg _) ?_
      have hev : ∀ᶠ y in 𝓝 x, ia y < 2 * ia x :=
        continuous_ia.continuousAt.eventually_lt_const (by linarith)
      filter_upwards [hev] with y hy
      rw [Real.norm_eq_abs]
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      refine (lam_sq hK hlip hR y x).trans ?_
      rw [mul_pow, Real.sq_sqrt hc0, hbx, hc]
      have hby : bb R y ≤ 2 * ia x := by
        unfold bb; split_ifs
        · exact hy.le
        · linarith
      have hc1 : 0 ≤ (K / R) ^ 2 * ‖y - x‖ ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hby hc1]
    calc ‖fderiv ℝ (lam R) x‖ ^ 2 ≤ √c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = c := Real.sq_sqrt hc0
  · have h0 : fderiv ℝ (lam R) x = 0 := by
      refine IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y => ?_)
      rw [lam_eq_zero hR (not_lt.mp hx)]
      exact lam_nonneg R y
    rw [h0, norm_zero, zero_pow two_ne_zero]
    have := bb_nonneg R x
    positivity

end LJ.Exp
