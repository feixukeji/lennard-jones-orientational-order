import LJ.Certificate
import LJ.Num.TauBounds

/-!
# Theta sums of the triangular lattice

`Th j τ = ∑_{v ≠ 0} |v|^{2j} e^{-τ|v|²}` over the triangular lattice with minimal distance 1,
their derivatives, the Gaussian pairs and the functional equations.
-/

open MeasureTheory Set
open scoped Real FourierTransform

namespace LJ

open OAI.SharpPlanar (b b_pos b_sq hexNat)

/-- `∑_{v ≠ 0} |v|^{2j} e^{-τ|v|²}`. -/
noncomputable def Th (j : ℕ) (τ : ℝ) : ℝ :=
  ∑' p : NZ, (hexNat p.1 : ℝ) ^ j * Real.exp (-τ * hexNat p.1)

lemma summable_Th (j : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Summable (fun p : NZ => (hexNat p.1 : ℝ) ^ j * Real.exp (-τ * hexNat p.1)) := by
  obtain ⟨E, hE, he⟩ := exp_le_decay hτ (j + 2)
  have h := summable_hex_of_bound (f := fun p => (hexNat p : ℝ) ^ j * Real.exp (-τ * hexNat p)) E
    (fun p => by
      have h0 : (0 : ℝ) ≤ hexNat p := Nat.cast_nonneg _
      rw [abs_of_nonneg (by positivity)]
      refine (mul_le_mul (pow_le_pow_left₀ h0 (by linarith : (hexNat p : ℝ) ≤ 1 + hexNat p) j)
        (he _ h0) (Real.exp_pos _).le (by positivity)).trans (le_of_eq ?_)
      rw [pow_add]; field_simp)
  exact h.comp_injective Subtype.val_injective

lemma Th_pos (j : ℕ) {τ : ℝ} (hτ : 0 < τ) : 0 < Th j τ := by
  have h1 : ∀ p : NZ, 0 < (hexNat p.1 : ℝ) ^ j * Real.exp (-τ * hexNat p.1) := fun p => by
    have := one_le_hexNat p
    positivity
  exact (summable_Th j hτ).tsum_pos (fun p => (h1 p).le) ⟨(1, 0), by decide⟩ (h1 _)

lemma hasDerivAt_Th (j : ℕ) {τ : ℝ} (hτ : 0 < τ) : HasDerivAt (Th j) (-Th (j + 1) τ) τ := by
  have h := hasDerivAt_tsum_of_isPreconnected (t := Ioi (τ / 2)) (y₀ := τ) (y := τ)
    (g := fun (p : NZ) (y : ℝ) => (hexNat p.1 : ℝ) ^ j * Real.exp (-y * hexNat p.1))
    (g' := fun (p : NZ) (y : ℝ) => -((hexNat p.1 : ℝ) ^ (j + 1) * Real.exp (-y * hexNat p.1)))
    (summable_Th (j + 1) (half_pos hτ)) isOpen_Ioi isPreconnected_Ioi
    (fun p y _ => by
      have h1 := (((hasDerivAt_id' y).fun_neg.mul_const (hexNat p.1 : ℝ)).exp).const_mul
        ((hexNat p.1 : ℝ) ^ j)
      refine h1.congr_deriv ?_
      ring)
    (fun p y hy => by
      rw [norm_neg, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have h0 : (0 : ℝ) ≤ hexNat p.1 := Nat.cast_nonneg _
      have h1 : τ / 2 ≤ y := (mem_Ioi.mp hy).le
      nlinarith)
    (by simpa using half_lt_self hτ) (summable_Th j hτ) (by simpa using half_lt_self hτ)
  refine h.congr_deriv ?_
  rw [tsum_neg]; rfl

/-- Comparison with the sums used by the checkers. -/
lemma Th_eq_th {j : ℕ} (hj : j ≤ 2) {t : ℝ} (ht : 18 / 5 ≤ t) :
    Th j t = 6 * Real.exp (-t) * LJCheck.th j 1 t := by
  have hs := LJCheck.th_summable hj (σ := 0) zero_le_one ht
  have h := (LJCheck.tsum_sector (F := LJCheck.thF j 0 t) hs).2
  rw [mul_assoc, ← LJCheck.th_zero_eq]
  refine Eq.trans ?_ h
  unfold Th LJCheck.thF
  refine tsum_congr fun p => ?_
  congr 2; ring

/-! ### Gaussian pairs -/

lemma integrable_sq_gaussian {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : Plane => ‖x‖ ^ 2 * Real.exp (-c * ‖x‖ ^ 2)) := by
  refine ((integrable_gaussian_plane (half_pos hc)).const_mul (2 / c)).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := Real.add_one_le_exp (c / 2 * ‖x‖ ^ 2)
  have h2 : ‖x‖ ^ 2 ≤ 2 / c * Real.exp (c / 2 * ‖x‖ ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma norm_exp_I (r : ℝ) : ‖Complex.exp ((r : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I r

/-- The Fourier transform of `|x|² e^{-c|x|²}`. -/
lemma fourier_sq_gaussian {c : ℝ} (hc : 0 < c) (ξ : Plane) :
    𝓕 (fun x : Plane => ((‖x‖ ^ 2 * Real.exp (-c * ‖x‖ ^ 2) : ℝ) : ℂ)) ξ =
      ((π / c ^ 2 * (1 - π ^ 2 * ‖ξ‖ ^ 2 / c) * Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2) / c) : ℝ) : ℂ) := by
  set F : ℝ → Plane → ℂ := fun c x =>
    Complex.exp ((↑(-2 * π * inner ℝ x ξ) : ℂ) * Complex.I) • ((Real.exp (-c * ‖x‖ ^ 2) : ℝ) : ℂ)
    with hF
  set F' : ℝ → Plane → ℂ := fun c x =>
    Complex.exp ((↑(-2 * π * inner ℝ x ξ) : ℂ) * Complex.I) •
      ((-‖x‖ ^ 2 * Real.exp (-c * ‖x‖ ^ 2) : ℝ) : ℂ) with hF'
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume)
    (F := F) (F' := F') (x₀ := c) (s := Ioi (c / 2))
    (bound := fun x : Plane => ‖x‖ ^ 2 * Real.exp (-(c / 2) * ‖x‖ ^ 2))
    (Ioi_mem_nhds (half_lt_self hc))
    (Filter.Eventually.of_forall fun y => by
      have : Continuous (F y) := by rw [hF]; fun_prop
      exact this.aestronglyMeasurable)
    (by
      refine (integrable_gaussian_plane hc).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · have : Continuous (F c) := by rw [hF]; fun_prop
        exact this.aestronglyMeasurable
      · rw [hF]; dsimp only
        rw [norm_smul, norm_exp_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le])
    (by
      have : Continuous (F' c) := by rw [hF']; fun_prop
      exact this.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x y hy => by
      rw [hF']; dsimp only
      rw [norm_smul, norm_exp_I, one_mul, Complex.norm_real, neg_mul, norm_neg,
        Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      have h1 : c / 2 ≤ y := (mem_Ioi.mp hy).le
      nlinarith [sq_nonneg ‖x‖])
    (integrable_sq_gaussian (half_pos hc))
    (Filter.Eventually.of_forall fun x y _ => by
      have h1 := (((hasDerivAt_id' y).fun_neg.mul_const (‖x‖ ^ 2)).exp).ofReal_comp.const_smul
        (Complex.exp ((↑(-2 * π * inner ℝ x ξ) : ℂ) * Complex.I))
      refine h1.congr_deriv ?_
      rw [hF']; dsimp only
      congr 2; ring)
  have e1 : ∀ y ∈ Ioi (0 : ℝ), (∫ x, F y x) =
      ((π / y * Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2) / y) : ℝ) : ℂ) := by
    intro y hy
    have h := fourier_gaussian_real (mem_Ioi.mp hy) ξ
    rw [Real.fourier_eq'] at h
    rw [Complex.ofReal_mul, ← h]
  have h2 : HasDerivAt (fun y : ℝ => ((π / y * Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2) / y) : ℝ) : ℂ))
      ((-(π / c ^ 2 * (1 - π ^ 2 * ‖ξ‖ ^ 2 / c) * Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2) / c)) : ℝ) : ℂ) c := by
    have a1 := (hasDerivAt_inv hc.ne').const_mul π
    have a2 := ((hasDerivAt_inv hc.ne').const_mul (-(π ^ 2 * ‖ξ‖ ^ 2))).exp
    have a3 := (a1.mul a2).ofReal_comp
    refine (a3.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    · congr 1; simp only [div_eq_mul_inv]; field_simp; ring
    · simp only [Pi.mul_apply, div_eq_mul_inv]
  have h3 := key.2.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hc) fun y hy => (e1 y hy).symm)
  have h4 := h3.unique h2
  rw [Real.fourier_eq']
  have e2 : (∫ x : Plane, Complex.exp ((↑(-2 * π * inner ℝ x ξ) : ℂ) * Complex.I) •
      ((‖x‖ ^ 2 * Real.exp (-c * ‖x‖ ^ 2) : ℝ) : ℂ)) = -∫ x, F' c x := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    rw [hF']; dsimp only
    rw [← smul_neg, ← Complex.ofReal_neg]
    congr 2; ring
  rw [e2, h4, Complex.ofReal_neg, neg_neg]

end LJ
