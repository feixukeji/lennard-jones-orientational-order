import LJLow.Planar
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The symbol of the Laplacian on `ℤ²`

`sym k = 4 - 2 cos k₁ - 2 cos k₂` and `hst = ∫ log sym`.  The main result is `jensen_two`: for a
trigonometric polynomial `p` whose last frequency (in the lexicographic order, second coordinate
first) has the coefficient `a`, `∫ |p|² / sym ≥ |a|² exp (-hst)`.  It replaces the limit of large
tori in the paper (the claim `s ≥ s̄` in Section 13.3).
-/

namespace LJ.Low

open MeasureTheory Real Set Polynomial

/-! ### The normalized Lebesgue measure on `(0, 2π]` -/

/-- The normalized Lebesgue measure on `(0, 2π]`. -/
noncomputable def μ₁ : Measure ℝ := ENNReal.ofReal (2 * π)⁻¹ • volume.restrict (Ioc 0 (2 * π))

/-- The normalized Lebesgue measure on `(0, 2π]²`. -/
noncomputable def μ₂ : Measure (ℝ × ℝ) := μ₁.prod μ₁

instance : IsProbabilityMeasure μ₁ := ⟨by
  have h : 0 < 2 * π := by positivity
  rw [μ₁, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioc, smul_eq_mul, sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.mpr h.le),
    inv_mul_cancel₀ h.ne', ENNReal.ofReal_one]⟩

instance : IsProbabilityMeasure μ₂ := by unfold μ₂; infer_instance

lemma integral_μ₁ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ x, f x ∂μ₁ = (2 * π)⁻¹ • ∫ x in (0)..(2 * π), f x := by
  have h : 0 < 2 * π := by positivity
  rw [μ₁, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr h.le),
    intervalIntegral.integral_of_le h.le]

lemma integrable_μ₁_iff {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    Integrable f μ₁ ↔ IntervalIntegrable f volume 0 (2 * π) := by
  have h : 0 < 2 * π := by positivity
  rw [μ₁, integrable_smul_measure (by simpa using h) ENNReal.ofReal_ne_top,
    intervalIntegrable_iff_integrableOn_Ioc_of_le h.le]
  rfl

lemma ae_μ₁_of_finite {p : ℝ → Prop} (h : {x ∈ Ioc 0 (2 * π) | ¬ p x}.Finite) :
    ∀ᵐ x ∂μ₁, p x := by
  rw [μ₁]
  refine Measure.ae_smul_measure ?_ _
  rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
  refine measure_mono_null ?_ (h.measure_zero volume)
  intro x hx
  simp only [mem_ofPred_eq, Classical.not_imp] at hx
  exact hx

lemma ae_eval_ne_zero {p : ℂ[X]} (hp : p ≠ 0) : ∀ᵐ θ ∂μ₁, p.eval (circleMap 0 1 θ) ≠ 0 := by
  refine ae_μ₁_of_finite ?_
  have hinj : InjOn (circleMap 0 1) (Ioc 0 (2 * π)) := by
    have h : (0 : ℝ) ≤ 2 * π := by positivity
    rw [← uIoc_of_le h]
    exact injOn_circleMap_of_abs_sub_le one_ne_zero (by simp)
  refine Set.Finite.of_finite_image (f := circleMap 0 1) ?_ (hinj.mono fun _ h => h.1)
  refine p.roots.finite_toSet.subset ?_
  rintro _ ⟨x, ⟨_, h⟩, rfl⟩
  rw [not_not] at h
  exact (mem_roots hp).mpr h

/-! ### Characters -/

/-- The character `θ ↦ e^{inθ}`. -/
noncomputable def ch (n : ℤ) (θ : ℝ) : ℂ := Complex.exp ((n * θ : ℝ) * Complex.I)

/-- The character `k ↦ e^{ik·x}` for a site `x`. -/
noncomputable def chS (x : Site) (k : ℝ × ℝ) : ℂ := ch x.1 k.1 * ch x.2 k.2

@[simp] lemma norm_ch (n : ℤ) (θ : ℝ) : ‖ch n θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

@[simp] lemma norm_chS (x : Site) (k : ℝ × ℝ) : ‖chS x k‖ = 1 := by simp [chS]

lemma ch_add (m n : ℤ) (θ : ℝ) : ch (m + n) θ = ch m θ * ch n θ := by
  rw [ch, ch, ch, ← Complex.exp_add]; congr 1; push_cast; ring

@[simp] lemma ch_zero (θ : ℝ) : ch 0 θ = 1 := by simp [ch]

lemma chS_add (x y : Site) (k : ℝ × ℝ) : chS (x + y) k = chS x k * chS y k := by
  simp only [chS, Prod.fst_add, Prod.snd_add, ch_add]; ring

@[simp] lemma chS_zero (k : ℝ × ℝ) : chS 0 k = 1 := by simp [chS]

lemma ch_natCast (n : ℕ) (θ : ℝ) : ch n θ = circleMap 0 1 θ ^ n := by
  rw [ch, circleMap, zero_add, Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

@[fun_prop] lemma continuous_ch (n : ℤ) : Continuous (ch n) := by unfold ch; fun_prop

@[fun_prop] lemma continuous_chS (x : Site) : Continuous (chS x) := by unfold chS; fun_prop

lemma integral_ch (n : ℤ) : ∫ θ, ch n θ ∂μ₁ = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · rw [integral_μ₁]
    have hc : (n * Complex.I : ℂ) ≠ 0 := by simp [h]
    have h1 : ∀ θ : ℝ, ch n θ = Complex.exp ((n * Complex.I) * θ) := by
      intro θ; rw [ch]; congr 1; push_cast; ring
    simp_rw [h1]
    rw [integral_exp_mul_complex hc]
    have h2 : Complex.exp ((n * Complex.I) * ((2 * π : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨n, by push_cast; ring⟩
    rw [h2]
    simp

lemma integral_chS (x : Site) : ∫ k, chS x k ∂μ₂ = if x = 0 then 1 else 0 := by
  unfold chS μ₂
  rw [integral_prod_mul (ch x.1) (ch x.2), integral_ch, integral_ch]
  by_cases h1 : x.1 = 0 <;> by_cases h2 : x.2 = 0 <;> simp [h1, h2, Prod.ext_iff]

lemma norm_sq_ch_one (θ : ℝ) : ‖ch 1 θ - 1‖ ^ 2 = 2 - 2 * cos θ := by
  have h1 : ch 1 θ = (cos θ : ℂ) + (sin θ : ℂ) * Complex.I := by
    rw [ch, Complex.exp_mul_I]; push_cast; simp
  rw [h1, Complex.sq_norm, Complex.normSq_apply]
  have h2 := sin_sq_add_cos_sq θ
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.one_re,
    Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add, Complex.one_im, sub_zero]
  nlinarith

lemma norm_ch_sub_one (n : ℤ) (θ : ℝ) : ‖ch n θ - 1‖ ≤ |(n : ℝ)| * ‖ch 1 θ - 1‖ := by
  have h : ∀ n : ℕ, ‖ch n θ - 1‖ ≤ n * ‖ch 1 θ - 1‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : ch ((n + 1 : ℕ) : ℤ) θ - 1 = ch n θ * (ch 1 θ - 1) + (ch n θ - 1) := by
        rw [Nat.cast_succ, ch_add]; ring
      rw [h1]
      calc _ ≤ ‖ch n θ * (ch 1 θ - 1)‖ + ‖ch n θ - 1‖ := norm_add_le _ _
        _ ≤ ‖ch 1 θ - 1‖ + n * ‖ch 1 θ - 1‖ := by
          rw [norm_mul, norm_ch, one_mul]; gcongr
        _ = _ := by push_cast; ring
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using h m
  · have h1 : ch (-(m : ℤ)) θ - 1 = -(ch (-(m : ℤ)) θ * (ch m θ - 1)) := by
      have : ch (-(m : ℤ)) θ * ch m θ = 1 := by rw [← ch_add]; simp
      linear_combination this
    rw [h1, norm_neg, norm_mul, norm_ch, one_mul]
    simpa using h m

/-! ### The symbol -/

/-- The symbol of the Laplacian. -/
noncomputable def sym (k : ℝ × ℝ) : ℝ := 4 - 2 * cos k.1 - 2 * cos k.2

@[fun_prop] lemma continuous_sym : Continuous sym := by unfold sym; fun_prop

lemma sym_eq (k : ℝ × ℝ) : sym k = ‖ch 1 k.1 - 1‖ ^ 2 + ‖ch 1 k.2 - 1‖ ^ 2 := by
  rw [norm_sq_ch_one, norm_sq_ch_one, sym]; ring

lemma sym_nonneg (k : ℝ × ℝ) : 0 ≤ sym k := by rw [sym_eq]; positivity

lemma sym_le (k : ℝ × ℝ) : sym k ≤ 8 := by
  have h1 := neg_one_le_cos k.1
  have h2 := neg_one_le_cos k.2
  unfold sym; linarith

lemma le_sym (k : ℝ × ℝ) : ‖ch 1 k.1 - 1‖ ^ 2 ≤ sym k := by
  rw [sym_eq]; linarith [sq_nonneg ‖ch 1 k.2 - 1‖]

lemma norm_chS_sub_sq (x y : Site) (k : ℝ × ℝ) : ‖chS x k - chS y k‖ ^ 2 ≤
    2 * (((x.1 - y.1 : ℤ) : ℝ) ^ 2 + ((x.2 - y.2 : ℤ) : ℝ) ^ 2) * sym k := by
  set d := x - y with hd
  have h1 : chS x k - chS y k = chS y k * (ch d.1 k.1 * (ch d.2 k.2 - 1) + (ch d.1 k.1 - 1)) := by
    have : x = d + y := by rw [hd]; abel
    rw [this, chS_add]
    simp only [chS]; ring
  have h2 : ‖chS x k - chS y k‖ ≤ |(d.2 : ℝ)| * ‖ch 1 k.2 - 1‖ + |(d.1 : ℝ)| * ‖ch 1 k.1 - 1‖ := by
    rw [h1, norm_mul, norm_chS, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_ch, one_mul]
    exact add_le_add (norm_ch_sub_one _ _) (norm_ch_sub_one _ _)
  have h3 : ((x.1 - y.1 : ℤ) : ℝ) = d.1 := rfl
  have h4 : ((x.2 - y.2 : ℤ) : ℝ) = d.2 := rfl
  rw [h3, h4, sym_eq]
  set u := ‖ch 1 k.1 - 1‖
  set v := ‖ch 1 k.2 - 1‖
  calc ‖chS x k - chS y k‖ ^ 2 ≤ (|(d.2 : ℝ)| * v + |(d.1 : ℝ)| * u) ^ 2 := by gcongr
    _ ≤ 2 * ((|(d.2 : ℝ)| * v) ^ 2 + (|(d.1 : ℝ)| * u) ^ 2) := by
      nlinarith [sq_nonneg (|(d.2 : ℝ)| * v - |(d.1 : ℝ)| * u)]
    _ = 2 * ((d.2 : ℝ) ^ 2 * v ^ 2 + (d.1 : ℝ) ^ 2 * u ^ 2) := by
      rw [mul_pow, mul_pow, sq_abs, sq_abs]
    _ ≤ _ := by nlinarith [sq_nonneg ((d.2 : ℝ) * u), sq_nonneg ((d.1 : ℝ) * v)]

/-- The polynomial `X - 1`. -/
lemma eval_X_sub_one (θ : ℝ) : (X - C 1 : ℂ[X]).eval (circleMap 0 1 θ) = ch 1 θ - 1 := by
  have := ch_natCast 1 θ
  rw [pow_one, Nat.cast_one] at this
  simp [this]

lemma ae_ch_one_ne : ∀ᵐ θ ∂μ₁, ch 1 θ - 1 ≠ 0 := by
  filter_upwards [ae_eval_ne_zero (X_sub_C_ne_zero (1 : ℂ))] with θ h
  rwa [eval_X_sub_one] at h

lemma ae_fst {p : ℝ → Prop} (h : ∀ᵐ θ ∂μ₁, p θ) : ∀ᵐ k ∂μ₂, p k.1 :=
  Measure.quasiMeasurePreserving_fst.ae h

lemma ae_sym_pos : ∀ᵐ k ∂μ₂, 0 < sym k := by
  filter_upwards [ae_fst ae_ch_one_ne] with k h
  exact lt_of_lt_of_le (by positivity) (le_sym k)

lemma integrable_log_ch : Integrable (fun θ => log ‖ch 1 θ - 1‖) μ₁ := by
  rw [integrable_μ₁_iff]
  have := (X - C 1 : ℂ[X]).intervalIntegrable_mahlerMeasure
  simp_rw [eval_X_sub_one] at this
  exact this

lemma integral_log_ch : ∫ θ, log ‖ch 1 θ - 1‖ ∂μ₁ = 0 := by
  have h := logMahlerMeasure_X_sub_C (1 : ℂ)
  rw [logMahlerMeasure_def, circleAverage_def] at h
  simp_rw [eval_X_sub_one] at h
  rw [integral_μ₁, h]
  simp

lemma integrable_log_sym : Integrable (fun k => log (sym k)) μ₂ := by
  have h1 : Integrable (fun k : ℝ × ℝ => log 8 + |2 * log ‖ch 1 k.1 - 1‖|) μ₂ :=
    (integrable_const _).add ((integrable_log_ch.const_mul 2).abs.comp_fst μ₁)
  refine h1.mono' (measurable_log.comp continuous_sym.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_fst ae_ch_one_ne] with k h
  have h2 : 0 < ‖ch 1 k.1 - 1‖ := norm_pos_iff.mpr h
  have h3 : 2 * log ‖ch 1 k.1 - 1‖ ≤ log (sym k) := by
    have := log_le_log (by positivity) (le_sym k)
    rwa [log_pow, Nat.cast_ofNat] at this
  have h4 : log (sym k) ≤ log 8 := log_le_log (lt_of_lt_of_le (by positivity) (le_sym k)) (sym_le k)
  have h5 : 0 ≤ log 8 := log_nonneg (by norm_num)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_abs_le (2 * log ‖ch 1 k.1 - 1‖)]
  · linarith [abs_nonneg (2 * log ‖ch 1 k.1 - 1‖)]

/-- The entropy constant `𝔥 = ∫ log (4 - 2 cos k₁ - 2 cos k₂) dk / 4π²`. -/
noncomputable def hst : ℝ := ∫ k, log (sym k) ∂μ₂

lemma hst_nonneg : 0 ≤ hst := by
  have h1 : ∫ k : ℝ × ℝ, 2 * log ‖ch 1 k.1 - 1‖ ∂μ₂ = 0 := by
    rw [μ₂, integral_fun_fst (fun θ => 2 * log ‖ch 1 θ - 1‖)]
    simp [integral_const_mul, integral_log_ch]
  rw [← h1, hst]
  refine integral_mono_ae ((integrable_log_ch.const_mul 2).comp_fst μ₁) integrable_log_sym ?_
  filter_upwards [ae_fst ae_ch_one_ne] with k h
  have h2 : 0 < ‖ch 1 k.1 - 1‖ := norm_pos_iff.mpr h
  have := log_le_log (by positivity) (le_sym k)
  rwa [log_pow, Nat.cast_ofNat] at this

/-! ### Jensen's inequality -/

/-- One variable: `∫ |p|² / w ≥ |a|² exp (-∫ log w)` for a trigonometric polynomial with last
coefficient `a`. -/
theorem jensen_one {J : Type*} [Fintype J] (n : J → ℤ) (a : J → ℂ) (N : ℤ) (hn : ∀ j, n j ≤ N)
    {w : ℝ → ℝ} (hw : ∀ᵐ θ ∂μ₁, 0 < w θ) (hlog : Integrable (fun θ => log (w θ)) μ₁)
    (hint : Integrable (fun θ => ‖∑ j, a j * ch (n j) θ‖ ^ 2 / w θ) μ₁) :
    ‖∑ j with n j = N, a j‖ ^ 2 * exp (-∫ θ, log (w θ) ∂μ₁) ≤
      ∫ θ, ‖∑ j, a j * ch (n j) θ‖ ^ 2 / w θ ∂μ₁ := by
  set A := ∑ j with n j = N, a j with hA
  by_cases hA0 : A = 0
  · rw [hA0, norm_zero, zero_pow two_ne_zero, zero_mul]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hw] with θ h
    exact div_nonneg (sq_nonneg _) h.le
  obtain ⟨m, hmN, hm⟩ : ∃ m : ℤ, m ≤ N ∧ ∀ j, m ≤ n j := by
    obtain ⟨m, hm⟩ := (Set.finite_range n).bddBelow
    exact ⟨min m N, min_le_right _ _, fun j => (min_le_left _ _).trans (hm (Set.mem_range_self j))⟩
  set p : ℂ[X] := ∑ j, monomial (n j - m).toNat (a j) with hp
  have heval : ∀ θ, ‖p.eval (circleMap 0 1 θ)‖ = ‖∑ j, a j * ch (n j) θ‖ := by
    intro θ
    have h1 : p.eval (circleMap 0 1 θ) = ch (-m) θ * ∑ j, a j * ch (n j) θ := by
      rw [hp, eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eval_monomial, ← ch_natCast, Int.toNat_of_nonneg (by linarith [hm j]), sub_eq_add_neg,
        ch_add]
      ring
    rw [h1, norm_mul, norm_ch, one_mul]
  have hcoeff : p.coeff (N - m).toNat = A := by
    rw [hp, finsetSum_coeff, hA, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_monomial]
    refine if_congr ?_ rfl rfl
    have := hm j
    omega
  have hdeg : p.natDegree ≤ (N - m).toNat := by
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans ?_
    have := hn j
    omega
  have hlead : p.leadingCoeff = A := by
    rw [leadingCoeff, natDegree_eq_of_le_of_coeff_ne_zero hdeg (by rwa [hcoeff]), hcoeff]
  have hp0 : p ≠ 0 := fun h => hA0 (by rw [← hlead, h, leadingCoeff_zero])
  have hApos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
  have hintp : Integrable (fun θ => log ‖p.eval (circleMap 0 1 θ)‖) μ₁ :=
    (integrable_μ₁_iff _).mpr p.intervalIntegrable_mahlerMeasure
  have hmahler : log ‖A‖ ≤ ∫ θ, log ‖p.eval (circleMap 0 1 θ)‖ ∂μ₁ := by
    have h1 := p.leadingCoeff_le_mahlerMeasure
    rw [hlead, mahlerMeasure_def_of_ne_zero hp0] at h1
    rw [integral_μ₁, smul_eq_mul]
    have := log_le_log hApos h1
    rwa [log_exp] at this
  set L := 2 * log ‖A‖ - ∫ θ, log (w θ) ∂μ₁ with hL
  have hint2 : Integrable (fun θ => exp L * (1 + (2 * log ‖p.eval (circleMap 0 1 θ)‖ - log (w θ))
      - L)) μ₁ :=
    ((((integrable_const _).add ((hintp.const_mul 2).sub hlog)).sub (integrable_const _)).const_mul
      _)
  have h1 : ∫ θ, exp L * (1 + (2 * log ‖p.eval (circleMap 0 1 θ)‖ - log (w θ)) - L) ∂μ₁ =
      exp L * (1 + (2 * ∫ θ, log ‖p.eval (circleMap 0 1 θ)‖ ∂μ₁ - ∫ θ, log (w θ) ∂μ₁) - L) := by
    rw [integral_const_mul]
    congr 1
    have e1 : ∫ θ, (1 + (2 * log ‖p.eval (circleMap 0 1 θ)‖ - log (w θ)) - L) ∂μ₁ =
        ∫ θ, (1 + (2 * log ‖p.eval (circleMap 0 1 θ)‖ - log (w θ))) ∂μ₁ - ∫ _, L ∂μ₁ :=
      integral_sub ((integrable_const _).add ((hintp.const_mul 2).sub hlog)) (integrable_const _)
    have e2 : ∫ θ, (1 + (2 * log ‖p.eval (circleMap 0 1 θ)‖ - log (w θ))) ∂μ₁ =
        ∫ _, (1 : ℝ) ∂μ₁ + ∫ θ, (2 * log ‖p.eval (circleMap 0 1 θ)‖ - log (w θ)) ∂μ₁ :=
      integral_add (integrable_const _) ((hintp.const_mul 2).sub hlog)
    have e3 : ∫ θ, (2 * log ‖p.eval (circleMap 0 1 θ)‖ - log (w θ)) ∂μ₁ =
        ∫ θ, 2 * log ‖p.eval (circleMap 0 1 θ)‖ ∂μ₁ - ∫ θ, log (w θ) ∂μ₁ :=
      integral_sub (hintp.const_mul 2) hlog
    rw [e1, e2, e3, integral_const_mul]
    simp
  have h2 : ∫ θ, exp L * (1 + (2 * log ‖p.eval (circleMap 0 1 θ)‖ - log (w θ)) - L) ∂μ₁ ≤
      ∫ θ, ‖∑ j, a j * ch (n j) θ‖ ^ 2 / w θ ∂μ₁ := by
    refine integral_mono_ae hint2 hint ?_
    filter_upwards [hw, ae_eval_ne_zero hp0] with θ hθ hθ'
    show exp L * (1 + (2 * log ‖p.eval (circleMap 0 1 θ)‖ - log (w θ)) - L) ≤
      ‖∑ j, a j * ch (n j) θ‖ ^ 2 / w θ
    rw [← heval θ]
    have hF : 0 < ‖p.eval (circleMap 0 1 θ)‖ := norm_pos_iff.mpr hθ'
    set F := ‖p.eval (circleMap 0 1 θ)‖
    have h3 : 2 * log F - log (w θ) = log (F ^ 2 / w θ) := by
      rw [log_div (by positivity) hθ.ne', log_pow]; norm_num
    rw [h3]
    have h4 := add_one_le_exp (log (F ^ 2 / w θ) - L)
    rw [exp_sub, exp_log (by positivity)] at h4
    calc _ = exp L * (log (F ^ 2 / w θ) - L + 1) := by ring
      _ ≤ exp L * (F ^ 2 / w θ / exp L) := by gcongr
      _ = _ := by field_simp
  rw [h1] at h2
  refine le_trans ?_ h2
  have h5 : ‖A‖ ^ 2 * exp (-∫ θ, log (w θ) ∂μ₁) = exp L := by
    rw [hL, sub_eq_add_neg, exp_add, two_mul, exp_add, exp_log hApos, sq]
  rw [h5]
  have h6 : 1 ≤ 1 + (2 * ∫ θ, log ‖p.eval (circleMap 0 1 θ)‖ ∂μ₁ - ∫ θ, log (w θ) ∂μ₁) - L := by
    rw [hL]; linarith
  nlinarith [exp_pos L]

/-- Two variables. -/
theorem jensen_two {J : Type*} [Fintype J] (n : J → Site) (a : J → ℂ) (N : Site)
    (hn : ∀ j, (n j).2 < N.2 ∨ ((n j).2 = N.2 ∧ (n j).1 ≤ N.1))
    (hint : Integrable (fun k => ‖∑ j, a j * chS (n j) k‖ ^ 2 / sym k) μ₂) :
    ‖∑ j with n j = N, a j‖ ^ 2 * exp (-hst) ≤ ∫ k, ‖∑ j, a j * chS (n j) k‖ ^ 2 / sym k ∂μ₂ := by
  classical
  set g : ℝ → ℝ := fun x => ∫ y, log (sym (x, y)) ∂μ₁ with hg
  have hgint : Integrable g μ₁ := integrable_log_sym.integral_prod_left
  have hhst : hst = ∫ x, g x ∂μ₁ := integral_prod _ integrable_log_sym
  have hFint := hint.integral_prod_left
  -- first step: integration over the second variable
  let J' := {j : J // (n j).2 = N.2}
  have hterm : ∀ (x y : ℝ), ∑ j, a j * chS (n j) (x, y) =
      ∑ j, (a j * ch (n j).1 x) * ch (n j).2 y := by
    intro x y
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [chS]; ring
  have hsub : ∀ x, ∑ j with (n j).2 = N.2, a j * ch (n j).1 x =
      ∑ j : J', a j.1 * ch (n j.1).1 x := by
    intro x
    rw [← Finset.sum_subtype_eq_sum_filter]
    simp only [Finset.subtype_univ]
    rfl
  have step1 : ∀ᵐ x ∂μ₁, ‖∑ j : J', a j.1 * ch (n j.1).1 x‖ ^ 2 / exp (g x) ≤
      ∫ y, ‖∑ j, a j * chS (n j) (x, y)‖ ^ 2 / sym (x, y) ∂μ₁ := by
    filter_upwards [ae_ch_one_ne, integrable_log_sym.prod_right_ae, hint.prod_right_ae]
      with x hx h1 h2
    have hpos : ∀ y, 0 < sym (x, y) := fun y =>
      lt_of_lt_of_le (by have := norm_pos_iff.mpr hx; positivity) (le_sym (x, y))
    simp_rw [hterm] at h2 ⊢
    have h3 := jensen_one (fun j => (n j).2) (fun j => a j * ch (n j).1 x) N.2
      (fun j => (hn j).elim le_of_lt fun h => h.1.le) (Filter.Eventually.of_forall hpos) h1 h2
    rw [hsub, exp_neg] at h3
    rwa [div_eq_mul_inv]
  -- second step: integration over the first variable
  have hint' : Integrable (fun x => ‖∑ j : J', a j.1 * ch (n j.1).1 x‖ ^ 2 / exp (g x)) μ₁ := by
    refine hFint.mono' ?_ ?_
    · refine AEStronglyMeasurable.div₀ ?_ ?_
      · exact (Continuous.aestronglyMeasurable (by fun_prop))
      · exact continuous_exp.comp_aestronglyMeasurable hgint.aestronglyMeasurable
    · filter_upwards [step1] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hx
  have h4 := jensen_one (fun j : J' => (n j.1).1) (fun j => a j.1) N.1
    (fun j => (hn j.1).elim (fun h => absurd j.2 h.ne) fun h => h.2)
    (w := fun x => exp (g x)) (Filter.Eventually.of_forall fun x => exp_pos _)
    (by simpa only [log_exp] using hgint) hint'
  simp only [log_exp] at h4
  have h5 : ∑ j : J' with (n j.1).1 = N.1, a j.1 = ∑ j with n j = N, a j := by
    rw [Finset.sum_filter, Finset.sum_filter]
    have h6 : ∑ j : J', (if (n j.1).1 = N.1 then a j.1 else 0) =
        ∑ j with (n j).2 = N.2, if (n j).1 = N.1 then a j else 0 := by
      rw [← Finset.sum_subtype_eq_sum_filter]
      simp only [Finset.subtype_univ]
      rfl
    rw [h6, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : (n j).1 = N.1 <;> by_cases h2 : (n j).2 = N.2 <;> simp [h1, h2, Prod.ext_iff]
  rw [h5, ← hhst] at h4
  refine h4.trans ?_
  rw [show ∫ k, ‖∑ j, a j * chS (n j) k‖ ^ 2 / sym k ∂μ₂ =
    ∫ x, ∫ y, ‖∑ j, a j * chS (n j) (x, y)‖ ^ 2 / sym (x, y) ∂μ₁ ∂μ₁ from integral_prod _ hint]
  exact integral_mono_ae hint' hFint step1

end LJ.Low
