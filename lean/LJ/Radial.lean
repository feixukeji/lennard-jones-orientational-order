import LJ.Pair
import LJ.StatementMinorant

/-!
# Radial functions on the plane from a radial pair

`P.fn a x = f(|x|² / a²)` for a `RadialPair` `P`; its Fourier transform is
`a² b g(a² b² |ξ|²)`, `b = √3/2`.
-/

open MeasureTheory Set
open scoped Real FourierTransform

namespace LJ

open OAI.SharpPlanar (b b_pos b_sq hexNat)

namespace RadialPair

variable (P : RadialPair) {a : ℝ}

noncomputable def fn (a : ℝ) (x : Plane) : ℝ := P.f (‖x‖ ^ 2 / a ^ 2)

lemma continuous_fn (a : ℝ) : Continuous (P.fn a) :=
  P.continuous_f.comp (by fun_prop)

lemma fn_smul (ha : 0 < a) (x : Plane) :
    P.fn a ((a * Real.sqrt b) • x) = P.f (b * ‖x‖ ^ 2) := by
  have hs : Real.sqrt b ^ 2 = b := Real.sq_sqrt b_pos.le
  have h0 : 0 ≤ a * Real.sqrt b := mul_nonneg ha.le (Real.sqrt_nonneg _)
  unfold fn
  rw [norm_smul, Real.norm_of_nonneg h0, mul_pow, mul_pow, hs]
  congr 1
  field_simp

lemma scale_pos (ha : 0 < a) : 0 < a * Real.sqrt b := mul_pos ha (Real.sqrt_pos.mpr b_pos)

lemma integrable_fn (ha : 0 < a) : Integrable (P.fn a) := by
  have h1 : Integrable (fun x : Plane => (P.f (b * ‖x‖ ^ 2))) := by
    have := P.integrable_fx.re
    exact this.congr (Filter.Eventually.of_forall fun x => by simp [fx])
  have h2 := (integrable_comp_smul_iff volume (P.fn a) (scale_pos ha).ne').mp
    (h1.congr (Filter.Eventually.of_forall fun x => (P.fn_smul ha x).symm))
  exact h2

lemma fourier_fn (ha : 0 < a) (ξ : Plane) :
    𝓕 (fun x : Plane => (P.fn a x : ℂ)) ξ =
      ((a ^ 2 * b * P.g (a ^ 2 * b ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  set R := a * Real.sqrt b with hR
  have hR0 : 0 < R := scale_pos ha
  have hs : Real.sqrt b ^ 2 = b := Real.sq_sqrt b_pos.le
  have hR2 : R ^ 2 = a ^ 2 * b := by rw [hR, mul_pow, hs]
  have h1 := P.fourier (R • ξ)
  rw [Real.fourier_eq'] at h1
  set F : Plane → ℂ := fun x =>
    Complex.exp ((↑(-2 * π * inner ℝ x ξ) : ℂ) * Complex.I) • (P.fn a x : ℂ) with hF
  have h2 : (∫ x : Plane, Complex.exp ((↑(-2 * π * inner ℝ x (R • ξ)) : ℂ) * Complex.I) •
      (P.f (b * ‖x‖ ^ 2) : ℂ)) = ∫ x : Plane, F (R • x) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hF]
    rw [P.fn_smul ha x, inner_smul_left, inner_smul_right]
    simp
  rw [h2, Measure.integral_comp_smul volume F R] at h1
  have hd : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  rw [hd, abs_of_pos (inv_pos.mpr (pow_pos hR0 2))] at h1
  rw [Real.fourier_eq']
  have h3 : (∫ x : Plane, F x) = ((R ^ 2 : ℝ) : ℂ) * (P.g (b * ‖R • ξ‖ ^ 2) : ℂ) := by
    rw [← h1, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (pow_pos hR0 2).ne', Complex.ofReal_one, one_mul]
  change (∫ x : Plane, F x) = _
  have e : b * ‖R • ξ‖ ^ 2 = a ^ 2 * b ^ 2 * ‖ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hR0.le, mul_pow R ‖ξ‖ 2, hR2]; ring
  rw [h3, e, hR2, ← Complex.ofReal_mul]

lemma integrable_fourier_fn (ha : 0 < a) :
    Integrable (𝓕 (fun x : Plane => (P.fn a x : ℂ))) := by
  set R := a * Real.sqrt b with hR
  have hR0 : 0 < R := scale_pos ha
  have hs : Real.sqrt b ^ 2 = b := Real.sq_sqrt b_pos.le
  have hR2 : R ^ 2 = a ^ 2 * b := by rw [hR, mul_pow, hs]
  have h1 := P.integrable_fourier_fx
  rw [P.fourier_fx] at h1
  have h2 := ((integrable_comp_smul_iff volume
    (fun ξ : Plane => (P.g (b * ‖ξ‖ ^ 2) : ℂ)) hR0.ne').mpr h1).const_mul ((a ^ 2 * b : ℝ) : ℂ)
  refine h2.congr (Filter.Eventually.of_forall fun ξ => ?_)
  have e : b * ‖R • ξ‖ ^ 2 = a ^ 2 * b ^ 2 * ‖ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hR0.le, mul_pow R ‖ξ‖ 2, hR2]; ring
  dsimp only
  rw [P.fourier_fn ha ξ, e, ← Complex.ofReal_mul]

/-- A radial pair with nonnegative transform gives a positive definite radial function. -/
lemma isPosDefRadial (ha : 0 < a) (hg : ∀ y, 0 ≤ y → 0 ≤ P.g y) : IsPosDefRadial (P.fn a) where
  radial x y h := by unfold fn; rw [h]
  continuous := P.continuous_fn a
  integrable := P.integrable_fn ha
  integrable_fourier := P.integrable_fourier_fn ha
  fourier_nonneg ξ := ⟨_, mul_nonneg (mul_nonneg (sq_nonneg a) b_pos.le) (hg _ (by positivity)),
    P.fourier_fn ha ξ⟩

/-- Decay in `s` gives decay in `|x|`. -/
lemma fn_decay (ha : 0 < a) {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (h : ∀ s, 0 ≤ s → |P.f s| ≤ C / (1 + s) ^ k) :
    ∃ C' : ℝ, ∀ x : Plane, |P.fn a x| ≤ C' * ((1 + ‖x‖) ^ (2 * k))⁻¹ := by
  refine ⟨C * (2 * (1 + a ^ 2)) ^ k, fun x => ?_⟩
  have hs : 0 ≤ ‖x‖ ^ 2 / a ^ 2 := by positivity
  refine (h _ hs).trans ?_
  have hx := norm_nonneg x
  have h1 : (1 + ‖x‖) ^ 2 ≤ 2 * (1 + a ^ 2) * (1 + ‖x‖ ^ 2 / a ^ 2) := by
    have e : 2 * (1 + a ^ 2) * (1 + ‖x‖ ^ 2 / a ^ 2) =
        2 * (1 + ‖x‖ ^ 2) + 2 * (a ^ 2 + ‖x‖ ^ 2 / a ^ 2) := by field_simp; ring
    have h2 : 0 ≤ a ^ 2 + ‖x‖ ^ 2 / a ^ 2 := by positivity
    rw [e]
    nlinarith [sq_nonneg (1 - ‖x‖)]
  have h3 : (1 + ‖x‖) ^ (2 * k) ≤ (2 * (1 + a ^ 2)) ^ k * (1 + ‖x‖ ^ 2 / a ^ 2) ^ k := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 k
  rw [div_eq_mul_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  linarith

end RadialPair

/-- Vectors of the dual lattice of `a A₂` lie on the shells `a² b² |ξ|² ∈ {hexNat}`. -/
lemma dual_norm {a : ℝ} {ξ : Plane}
    (h : ∀ p : ℤ × ℤ, ∃ n : ℤ, inner ℝ ξ (triPoint a p) = (n : ℝ)) :
    ∃ q : ℤ × ℤ, a ^ 2 * b ^ 2 * ‖ξ‖ ^ 2 = hexNat q := by
  obtain ⟨m, hm⟩ := h (1, 0)
  obtain ⟨n, hn⟩ := h (0, 1)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [triPoint, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_zero] at hm hn
  refine ⟨(m, -n), ?_⟩
  rw [hexNat_cast, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, b_sq]
  push_cast
  have e1 : a * ξ 0 = m := by linarith
  have e2 : a * ξ 0 / 2 + a * (Real.sqrt 3 / 2 * ξ 1) = n := by linarith
  have e3 : a * (Real.sqrt 3 / 2 * ξ 1) = n - m / 2 := by rw [← e2, ← e1]; ring
  have e4 : a ^ 2 * (3 / 4) * ξ 1 ^ 2 = (n - m / 2 : ℝ) ^ 2 := by
    rw [← e3]
    linear_combination (-(a ^ 2 * ξ 1 ^ 2 / 4)) * h3
  calc a ^ 2 * (3 / 4) * (ξ 0 ^ 2 + ξ 1 ^ 2)
      = 3 / 4 * (a * ξ 0) ^ 2 + a ^ 2 * (3 / 4) * ξ 1 ^ 2 := by ring
    _ = _ := by rw [e1, e4]; ring

end LJ
