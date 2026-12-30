import LJ.Lattice
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ewald splitting of the Lennard-Jones potential

`W = VL + VS`, where `VL(s) = ∫₀^{τ₀} wt(τ) e^{-τs} dτ` is a superposition of Gaussians and
`VS(s) = e^{-τ₀ s} · (polynomial in 1/s)`.  The Fourier transform of `x ↦ VL(b|x|²)` is
`ξ ↦ VLhat(b|ξ|²)`.  Self-dual splitting parameter `τ₀ = κ = π / b`.
-/

open MeasureTheory Set intervalIntegral
open scoped Real FourierTransform Topology

namespace LJ

open OAI.SharpPlanar (b b_pos b_sq)

noncomputable def kappa : ℝ := π / b
noncomputable def tau0 : ℝ := kappa

lemma kappa_pos : 0 < kappa := div_pos Real.pi_pos b_pos
lemma tau0_pos : 0 < tau0 := kappa_pos

variable [Pot]

/-- The spectral weight: `W(s) = ∫₀^∞ wt(τ) e^{-τ s} dτ`. -/
noncomputable def wt (τ : ℝ) : ℝ := Pot.A * τ ^ 5 / 120 - Pot.B * τ ^ 2

noncomputable def VL (s : ℝ) : ℝ := ∫ τ in (0 : ℝ)..tau0, wt τ * Real.exp (-τ * s)

noncomputable def VL' (s : ℝ) : ℝ := ∫ τ in (0 : ℝ)..tau0, wt τ * (-τ * Real.exp (-τ * s))

/-- Short range part. -/
noncomputable def VS (s : ℝ) : ℝ := W s - VL s

noncomputable def VLhat (y : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..tau0,
    kappa * (Pot.A * τ ^ 4 / 120 - Pot.B * τ) * Real.exp (-(kappa ^ 2 * y) / τ)

noncomputable def VLhat' (y : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..tau0,
    -(kappa ^ 3) * (Pot.A * τ ^ 3 / 120 - Pot.B) * Real.exp (-(kappa ^ 2 * y) / τ)

lemma continuous_wt : Continuous wt := by unfold wt; fun_prop

/-! ### The incomplete Gamma integrals -/

/-- `e_n(x) = ∑_{j ≤ n} x^j / j!`. -/
noncomputable def expSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), x ^ j / (j.factorial : ℝ)

omit [Pot] in
lemma hasDerivAt_expSum (n : ℕ) (x : ℝ) :
    HasDerivAt (expSum n) (expSum n x - x ^ n / (n.factorial : ℝ)) x := by
  induction n with
  | zero =>
    have h : expSum 0 = fun _ => (1 : ℝ) := by
      funext y; simp [expSum]
    rw [h]
    simpa using hasDerivAt_const x (1 : ℝ)
  | succ n ih =>
    have h : expSum (n + 1) = fun y => expSum n y + y ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      funext y
      rw [expSum, expSum, Finset.sum_range_succ]
    have hp : HasDerivAt (fun y : ℝ => y ^ (n + 1) / ((n + 1).factorial : ℝ))
        (x ^ n / (n.factorial : ℝ)) x := by
      refine ((hasDerivAt_pow (n + 1) x).div_const _).congr_deriv ?_
      rw [Nat.factorial_succ]
      have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      try simp
    rw [h]
    refine (ih.add hp).congr_deriv ?_
    ring

lemma integral_pow_mul_exp (n : ℕ) {s : ℝ} (hs : s ≠ 0) (T : ℝ) :
    ∫ τ in (0 : ℝ)..T, τ ^ n * Real.exp (-τ * s) =
      (n.factorial : ℝ) / s ^ (n + 1) * (1 - Real.exp (-T * s) * expSum n (T * s)) := by
  set F : ℝ → ℝ := fun t =>
    (n.factorial : ℝ) / s ^ (n + 1) * (1 - Real.exp (-t * s) * expSum n (t * s)) with hF
  have hd : ∀ t : ℝ, HasDerivAt F (t ^ n * Real.exp (-t * s)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t * s)) (Real.exp (-t * s) * (-1 * s)) t :=
      (((hasDerivAt_id t).neg.mul_const s)).exp
    have h2 : HasDerivAt (fun t : ℝ => expSum n (t * s))
        ((expSum n (t * s) - (t * s) ^ n / (n.factorial : ℝ)) * (1 * s)) t :=
      by
        have h := (hasDerivAt_expSum n (t * s)).comp t ((hasDerivAt_id t).mul_const s)
        simpa only [Function.comp_def, id_eq] using h
    refine (((h1.mul h2).const_sub 1).const_mul _).congr_deriv ?_
    have h3 : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [mul_pow, pow_succ]
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous fun t : ℝ => t ^ n * Real.exp (-t * s)).intervalIntegrable _ _)]
  have h0 : F 0 = 0 := by
    have : expSum n 0 = 1 := by
      rw [expSum, Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; rw [zero_pow hj, zero_div]
      · intro h; simp at h
    simp [hF, this]
  rw [h0, sub_zero]

lemma integral_pow_mul_exp_le (n : ℕ) {s : ℝ} (hs : 0 < s) {T : ℝ} (hT : 0 ≤ T) :
    ∫ τ in (0 : ℝ)..T, τ ^ n * Real.exp (-τ * s) ≤ (n.factorial : ℝ) / s ^ (n + 1) := by
  rw [integral_pow_mul_exp n hs.ne']
  refine mul_le_of_le_one_right (by positivity) ?_
  have : 0 ≤ Real.exp (-T * s) * expSum n (T * s) :=
    mul_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun j _ => by positivity)
  linarith

/-! ### Explicit form of the short range part -/

/-- The polynomial in `1/s` such that `VS(s) = e^{-τ₀ s} Lpoly(s)`. -/
noncomputable def Lpoly (s : ℝ) : ℝ :=
  Pot.A * (s ^ 6)⁻¹ * expSum 5 (tau0 * s) -
    2 * Pot.B * (s ^ 3)⁻¹ * expSum 2 (tau0 * s)

lemma VL_eq {s : ℝ} (hs : s ≠ 0) : VL s = W s - Real.exp (-tau0 * s) * Lpoly s := by
  have h : ∀ τ : ℝ, wt τ * Real.exp (-τ * s) =
      Pot.A / 120 * (τ ^ 5 * Real.exp (-τ * s)) -
        Pot.B * (τ ^ 2 * Real.exp (-τ * s)) := by
    intro τ; unfold wt; ring
  unfold VL
  simp_rw [h]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun τ : ℝ => Pot.A / 120 * (τ ^ 5 * Real.exp (-τ * s))).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun τ : ℝ => Pot.B * (τ ^ 2 * Real.exp (-τ * s))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow_mul_exp 5 hs, integral_pow_mul_exp 2 hs]
  unfold W Lpoly
  have h5 : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
  have h2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [h5, h2]
  field_simp
  ring

lemma VS_eq {s : ℝ} (hs : s ≠ 0) : VS s = Real.exp (-tau0 * s) * Lpoly s := by
  unfold VS; rw [VL_eq hs]; ring

/-! ### Differentiability -/

lemma hasDerivAt_VL (s : ℝ) : HasDerivAt VL (VL' s) s := by
  have hcont : ∀ x : ℝ, Continuous fun τ : ℝ => wt τ * Real.exp (-τ * x) :=
    fun x => continuous_wt.mul (by fun_prop)
  have hcont' : Continuous fun τ : ℝ => wt τ * (-τ * Real.exp (-τ * s)) :=
    continuous_wt.mul (by fun_prop)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (s - 1) (s + 1) ×ˢ Icc 0 tau0)
    (f := fun p : ℝ × ℝ => wt p.2 * (-p.2 * Real.exp (-p.2 * p.1)))
    ((continuous_wt.comp continuous_snd).mul (by fun_prop)).continuousOn
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun x τ => wt τ * Real.exp (-τ * x))
    (F' := fun x τ => wt τ * (-τ * Real.exp (-τ * x)))
    (x₀ := s) (a := 0) (b := tau0) (s := Icc (s - 1) (s + 1)) (bound := fun _ => C)
    (Icc_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun x => (hcont x).aestronglyMeasurable)
    ((hcont s).intervalIntegrable _ _) hcont'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ hτ x hx => by
      rw [uIoc_of_le tau0_pos.le] at hτ
      exact hC (x, τ) ⟨hx, ⟨hτ.1.le, hτ.2⟩⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun τ _ x _ => by
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-τ * x)) (Real.exp (-τ * x) * (-τ * 1)) x :=
        ((hasDerivAt_id x).const_mul (-τ)).exp
      refine (h1.const_mul (wt τ)).congr_deriv ?_
      ring)
  exact h.2

lemma continuous_VL : Continuous VL :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_VL s).continuousAt

/-- `|wt τ| ≤ Kw τ²` on `[0, τ₀]`. -/
noncomputable def Kw : ℝ := Pot.A * tau0 ^ 3 / 120 + Pot.B

lemma Kw_nonneg : 0 ≤ Kw := by
  unfold Kw
  have := Pot.A_pos
  have := Pot.B_nonneg
  have := tau0_pos
  positivity

lemma abs_inner_poly_le {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ tau0) :
    |Pot.A * τ ^ 3 / 120 - Pot.B| ≤ Kw := by
  have ha := Pot.A_pos
  have hb := Pot.B_nonneg
  have h3 : τ ^ 3 ≤ tau0 ^ 3 := pow_le_pow_left₀ h0 h1 3
  have h4 : 0 ≤ Pot.A * τ ^ 3 / 120 := by positivity
  have h5 : Pot.A * τ ^ 3 / 120 ≤ Pot.A * tau0 ^ 3 / 120 := by
    apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 ha.le) (by norm_num)
  unfold Kw
  rw [abs_le]
  constructor <;> linarith

lemma abs_wt_le {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ tau0) : |wt τ| ≤ Kw * τ ^ 2 := by
  have h : wt τ = τ ^ 2 * (Pot.A * τ ^ 3 / 120 - Pot.B) := by
    unfold wt; ring
  rw [h, abs_mul, abs_of_nonneg (sq_nonneg τ), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_inner_poly_le h0 h1) (sq_nonneg τ)

lemma abs_integral_wt_le (n : ℕ) {s : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hb : ∀ τ ∈ Icc 0 tau0, |g τ| ≤ Kw * (τ ^ n * Real.exp (-τ * s))) :
    |∫ τ in (0 : ℝ)..tau0, g τ| ≤ Kw * ∫ τ in (0 : ℝ)..tau0, τ ^ n * Real.exp (-τ * s) := by
  have hc : Continuous fun τ : ℝ => τ ^ n * Real.exp (-τ * s) := by fun_prop
  rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le tau0_pos.le
    (Filter.Eventually.of_forall fun τ hτ => ?_) ((hc.const_mul Kw).intervalIntegrable _ _)
  exact hb τ ⟨hτ.1.le, hτ.2⟩

lemma abs_VL_le_pow {s : ℝ} (hs : 0 < s) : |VL s| ≤ Kw * (2 / s ^ 3) := by
  refine (abs_integral_wt_le 2 (s := s) (continuous_wt.mul (by fun_prop)) ?_).trans ?_
  · intro τ hτ
    change |wt τ * Real.exp (-τ * s)| ≤ _
    rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_wt_le hτ.1 hτ.2) (Real.exp_pos _).le
  · refine mul_le_mul_of_nonneg_left ?_ Kw_nonneg
    simpa [Nat.factorial] using integral_pow_mul_exp_le 2 hs tau0_pos.le

lemma abs_VL'_le_pow {s : ℝ} (hs : 0 < s) : |VL' s| ≤ Kw * (6 / s ^ 4) := by
  refine (abs_integral_wt_le 3 (s := s) (continuous_wt.mul (by fun_prop)) ?_).trans ?_
  · intro τ hτ
    have h : |wt τ * (-τ * Real.exp (-τ * s))| = |wt τ| * (τ * Real.exp (-τ * s)) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hτ.1, abs_of_pos (Real.exp_pos _)]
    change |wt τ * (-τ * Real.exp (-τ * s))| ≤ _
    rw [h]
    have h2 := mul_le_mul_of_nonneg_right (abs_wt_le hτ.1 hτ.2)
      (mul_nonneg hτ.1 (Real.exp_pos (-τ * s)).le)
    exact h2.trans (le_of_eq (by ring))
  · refine mul_le_mul_of_nonneg_left ?_ Kw_nonneg
    simpa [Nat.factorial] using integral_pow_mul_exp_le 3 hs tau0_pos.le

omit [Pot] in
/-- Generic decay: bounded near `0`, `O(s^{-k})` at infinity, gives `O((1+s)^{-k})`. -/
lemma decay_of_bounds {f : ℝ → ℝ} {k : ℕ} {M C : ℝ}
    (h0 : ∀ s, 0 ≤ s → s ≤ 1 → |f s| ≤ M) (h1 : ∀ s, 1 ≤ s → |f s| ≤ C / s ^ k) :
    ∃ D, 0 ≤ D ∧ ∀ s, 0 ≤ s → |f s| ≤ D / (1 + s) ^ k := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h0 0 le_rfl zero_le_one)
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (h1 1 le_rfl)
    simpa using this
  refine ⟨(M + C) * 2 ^ k, by positivity, fun s hs => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  rcases le_total s 1 with h | h
  · have h2 : (1 + s) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    calc |f s| * (1 + s) ^ k ≤ M * 2 ^ k :=
          mul_le_mul (h0 s hs h) h2 (by positivity) hM
      _ ≤ (M + C) * 2 ^ k := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hs0 : 0 < s := by linarith
    have h2 : (1 + s) ^ k ≤ (2 * s) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    calc |f s| * (1 + s) ^ k ≤ (C / s ^ k) * (2 * s) ^ k :=
          mul_le_mul (h1 s h) h2 (by positivity) (by positivity)
      _ = C * 2 ^ k := by
          rw [mul_pow]; field_simp
      _ ≤ (M + C) * 2 ^ k := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma decay_VL : ∃ D, 0 ≤ D ∧ ∀ s, 0 ≤ s → |VL s| ≤ D / (1 + s) ^ 3 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_VL.continuousOn
  refine decay_of_bounds (M := M) (C := Kw * 2) (fun s h0 h1 => hM s ⟨h0, h1⟩) (fun s hs => ?_)
  exact (abs_VL_le_pow (by linarith)).trans_eq (by ring)

lemma continuous_VL' : Continuous VL' := by
  have : VL' = fun s => ∫ τ in (0 : ℝ)..tau0, wt τ * (-τ * Real.exp (-τ * s)) := rfl
  rw [this]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (show Continuous (Function.uncurry fun s τ => wt τ * (-τ * Real.exp (-τ * s))) from
      (continuous_wt.comp continuous_snd).mul (by fun_prop)) 0 tau0

lemma decay_VL' : ∃ D, 0 ≤ D ∧ ∀ s, 0 ≤ s → |VL' s| ≤ D / (1 + s) ^ 4 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_VL'.continuousOn
  refine decay_of_bounds (M := M) (C := Kw * 6) (fun s h0 h1 => hM s ⟨h0, h1⟩) (fun s hs => ?_)
  exact (abs_VL'_le_pow (by linarith)).trans_eq (by ring)

/-! ### The dual side -/

omit [Pot] in
lemma kappa_sq_div_tau0 : kappa ^ 2 / tau0 = kappa := by
  unfold tau0
  have := kappa_pos.ne'
  field_simp

lemma exp_dual_le {y τ : ℝ} (hy : 0 ≤ y) (h0 : 0 < τ) (h1 : τ ≤ tau0) :
    Real.exp (-(kappa ^ 2 * y) / τ) ≤ Real.exp (-(kappa * y)) := by
  rw [Real.exp_le_exp, neg_div, neg_le_neg_iff]
  have hk := kappa_pos
  have h2 : kappa * y = kappa ^ 2 * y / tau0 := by
    rw [mul_div_right_comm, kappa_sq_div_tau0]
  rw [h2]
  exact div_le_div_of_nonneg_left (by positivity) h0 h1

omit [Pot] in
lemma measurable_exp_dual (y : ℝ) : Measurable fun τ : ℝ => Real.exp (-(kappa ^ 2 * y) / τ) :=
  Real.measurable_exp.comp (measurable_const.div measurable_id)

/-- Integrability of `p(τ) e^{-κ² y / τ}` for continuous `p` and `y ≥ 0`. -/
lemma intervalIntegrable_dual {p : ℝ → ℝ} (hp : Continuous p) {y : ℝ} (hy : 0 ≤ y) :
    IntervalIntegrable (fun τ => p τ * Real.exp (-(kappa ^ 2 * y) / τ)) volume 0 tau0 := by
  refine (hp.norm.intervalIntegrable 0 tau0).mono_fun'
    ((hp.measurable.mul (measurable_exp_dual y)).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun τ hτ => ?_)
  rw [uIoc_of_le tau0_pos.le] at hτ
  dsimp only
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) hy)) hτ.1.le

lemma abs_integral_dual_le {p : ℝ → ℝ} {y C : ℝ} (hy : 0 ≤ y) (hC : 0 ≤ C)
    (hb : ∀ τ ∈ Ioc 0 tau0, |p τ| ≤ C) :
    |∫ τ in (0 : ℝ)..tau0, p τ * Real.exp (-(kappa ^ 2 * y) / τ)| ≤
      C * Real.exp (-(kappa * y)) * tau0 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun τ => p τ * Real.exp (-(kappa ^ 2 * y) / τ)) (a := 0) (b := tau0)
    (C := C * Real.exp (-(kappa * y))) (fun τ hτ => by
      rw [uIoc_of_le tau0_pos.le] at hτ
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (hb τ hτ) (exp_dual_le hy hτ.1 hτ.2) (Real.exp_pos _).le hC)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos tau0_pos] at h
  exact h

lemma abs_VLhat_le {y : ℝ} (hy : 0 ≤ y) :
    |VLhat y| ≤ kappa * Kw * tau0 * Real.exp (-(kappa * y)) * tau0 := by
  have hk := kappa_pos
  have hK := Kw_nonneg
  have ht := tau0_pos
  refine (abs_integral_dual_le (p := fun τ => kappa * (Pot.A * τ ^ 4 / 120 - Pot.B * τ))
    (C := kappa * Kw * tau0) hy (by positivity) (fun τ hτ => ?_))
  have h : Pot.A * τ ^ 4 / 120 - Pot.B * τ =
      τ * (Pot.A * τ ^ 3 / 120 - Pot.B) := by ring
  rw [h, abs_mul, abs_mul, abs_of_pos hk, abs_of_pos hτ.1, mul_assoc,
    mul_comm Kw tau0]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hτ.2 (abs_inner_poly_le hτ.1.le hτ.2) (abs_nonneg _) ht.le) hk.le

lemma abs_VLhat'_le {y : ℝ} (hy : 0 ≤ y) :
    |VLhat' y| ≤ kappa ^ 3 * Kw * Real.exp (-(kappa * y)) * tau0 := by
  have hk := kappa_pos
  have hK := Kw_nonneg
  refine (abs_integral_dual_le (p := fun τ => -(kappa ^ 3) * (Pot.A * τ ^ 3 / 120 - Pot.B))
    (C := kappa ^ 3 * Kw) hy (by positivity) (fun τ hτ => ?_))
  rw [abs_mul, abs_neg, abs_of_pos (pow_pos hk 3)]
  exact mul_le_mul_of_nonneg_left (abs_inner_poly_le hτ.1.le hτ.2) (pow_pos hk 3).le

lemma hasDerivAt_VLhat {y : ℝ} (hy : 0 < y) : HasDerivAt VLhat (VLhat' y) y := by
  set p : ℝ → ℝ := fun τ => kappa * (Pot.A * τ ^ 4 / 120 - Pot.B * τ) with hp
  set q : ℝ → ℝ := fun τ => -(kappa ^ 3) * (Pot.A * τ ^ 3 / 120 - Pot.B) with hq
  have hpc : Continuous p := by rw [hp]; fun_prop
  have hqc : Continuous q := by rw [hq]; fun_prop
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun x τ => p τ * Real.exp (-(kappa ^ 2 * x) / τ))
    (F' := fun x τ => q τ * Real.exp (-(kappa ^ 2 * x) / τ))
    (x₀ := y) (a := 0) (b := tau0) (s := Ioi (y / 2)) (bound := fun τ => ‖q τ‖)
    (Ioi_mem_nhds (by linarith))
    (Filter.Eventually.of_forall fun x =>
      (hpc.measurable.mul (measurable_exp_dual x)).aestronglyMeasurable)
    (intervalIntegrable_dual hpc hy.le)
    ((hqc.measurable.mul (measurable_exp_dual y)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun τ hτ x hx => by
      rw [uIoc_of_le tau0_pos.le] at hτ
      have hx0 : 0 ≤ x := by
        have : y / 2 < x := hx
        linarith
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) hx0))
        hτ.1.le)
    (hqc.norm.intervalIntegrable _ _)
    (Filter.Eventually.of_forall fun τ hτ x _ => by
      rw [uIoc_of_le tau0_pos.le] at hτ
      have hτ0 : τ ≠ 0 := hτ.1.ne'
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-(kappa ^ 2 * x) / τ))
          (Real.exp (-(kappa ^ 2 * x) / τ) * (-(kappa ^ 2 * 1) / τ)) x :=
        ((((hasDerivAt_id x).const_mul (kappa ^ 2)).neg).div_const τ).exp
      refine (h1.const_mul (p τ)).congr_deriv ?_
      simp only [hp, hq]
      field_simp)
  exact h.2

/-! ### Fourier transform of the long range part -/

omit [Pot] in
lemma integral_gaussian_plane {c : ℝ} (hc : 0 < c) :
    ∫ x : Plane, Real.exp (-c * ‖x‖ ^ 2) = π / c := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Plane) hc
  rw [h]
  simp

lemma integrable_gaussian_plane {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : Plane => Real.exp (-c * ‖x‖ ^ 2)) := by
  by_contra h
  have h0 := integral_undef h
  rw [integral_gaussian_plane hc] at h0
  exact (div_pos Real.pi_pos hc).ne' h0

lemma integrable_VL_joint :
    Integrable (fun p : Plane × ℝ => wt p.2 * Real.exp (-(p.2 * b) * ‖p.1‖ ^ 2))
      (volume.prod (volume.restrict (Ioc 0 tau0))) := by
  have hm : AEStronglyMeasurable (fun p : Plane × ℝ => wt p.2 * Real.exp (-(p.2 * b) * ‖p.1‖ ^ 2))
      (volume.prod (volume.restrict (Ioc 0 tau0))) :=
    ((continuous_wt.comp continuous_snd).mul (by fun_prop)).aestronglyMeasurable
  rw [integrable_prod_iff' hm]
  have hb := b_pos
  constructor
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun τ hτ => ?_)
    exact (integrable_gaussian_plane (mul_pos hτ.1 hb)).const_mul (wt τ)
  · have hbound : IntegrableOn (fun τ : ℝ => Kw * tau0 * (π / b)) (Ioc 0 tau0) := by
      exact integrableOn_const (by simp)
    refine Integrable.mono' hbound ?_ ?_
    · exact (hm.norm.prod_swap).integral_prod_right'
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun τ hτ => ?_)
      have he : ∫ x : Plane, ‖wt τ * Real.exp (-(τ * b) * ‖x‖ ^ 2)‖ = |wt τ| * (π / (τ * b)) := by
        simp_rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        rw [MeasureTheory.integral_const_mul, integral_gaussian_plane (mul_pos hτ.1 hb)]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), he]
      have h1 := abs_wt_le hτ.1.le hτ.2
      have hπ := Real.pi_pos
      have hτ0 := hτ.1
      calc |wt τ| * (π / (τ * b)) ≤ (Kw * τ ^ 2) * (π / (τ * b)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = Kw * τ * (π / b) := by field_simp
        _ ≤ Kw * tau0 * (π / b) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ.2 Kw_nonneg) (by positivity)

omit [Pot] in
lemma fourier_gaussian_real {c : ℝ} (hc : 0 < c) (ξ : Plane) :
    𝓕 (fun x : Plane => (Real.exp (-c * ‖x‖ ^ 2) : ℂ)) ξ =
      (π / c : ℝ) * Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2) / c) := by
  have h := fourier_gaussian_innerProductSpace (V := Plane) (b := (c : ℂ))
    (by simpa using hc) ξ
  have hf : (fun x : Plane => (Real.exp (-c * ‖x‖ ^ 2) : ℂ)) =
      fun x : Plane => Complex.exp (-(c : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    funext x; push_cast; ring_nf
  rw [hf, h]
  have hrank : (Module.finrank ℝ Plane : ℂ) / 2 = 1 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  rw [hrank, Complex.cpow_one]
  push_cast
  ring_nf

/-- `𝓕 (x ↦ VL(b|x|²)) (ξ) = VLhat(b|ξ|²)`. -/
theorem fourier_VL (ξ : Plane) :
    𝓕 (fun x : Plane => (VL (b * ‖x‖ ^ 2) : ℂ)) ξ = VLhat (b * ‖ξ‖ ^ 2) := by
  have hb := b_pos
  set e : Plane → ℂ := fun x => Complex.exp ((↑(-2 * π * inner ℝ x ξ) : ℂ) * Complex.I) with he
  set F : Plane → ℝ → ℂ := fun x τ =>
    e x * ((wt τ * Real.exp (-(τ * b) * ‖x‖ ^ 2) : ℝ) : ℂ) with hF
  have hFint : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioc 0 tau0))) := by
    have h1 := integrable_VL_joint.ofReal (𝕜 := ℂ)
    refine h1.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact (by rw [he]; fun_prop : Continuous fun p : Plane × ℝ => e p.1).aestronglyMeasurable
    · simp only [he]
      rw [Complex.norm_exp_ofReal_mul_I]
  have hV : ∀ x : Plane, e x * (VL (b * ‖x‖ ^ 2) : ℂ) = ∫ τ in Ioc 0 tau0, F x τ := by
    intro x
    unfold VL
    rw [intervalIntegral.integral_of_le tau0_pos.le, ← integral_complex_ofReal,
      ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only [hF]
    congr 4
    ring
  rw [Real.fourier_eq']
  have h0 : (∫ x : Plane, Complex.exp ((↑(-2 * π * inner ℝ x ξ) : ℂ) * Complex.I) •
      (VL (b * ‖x‖ ^ 2) : ℂ)) = ∫ x : Plane, ∫ τ in Ioc 0 tau0, F x τ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simpa only [he, smul_eq_mul] using hV x)
  rw [h0, integral_integral_swap hFint]
  unfold VLhat
  rw [intervalIntegral.integral_of_le tau0_pos.le, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioc (fun τ hτ => ?_)
  have hτb : 0 < τ * b := mul_pos hτ.1 hb
  have h1 : ∫ x : Plane, F x τ =
      (wt τ : ℂ) * 𝓕 (fun x : Plane => (Real.exp (-(τ * b) * ‖x‖ ^ 2) : ℂ)) ξ := by
    rw [Real.fourier_eq', ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hF, he, smul_eq_mul]
    push_cast
    ring
  change ∫ x : Plane, F x τ = _
  rw [h1, fourier_gaussian_real hτb]
  have h2 : -(π ^ 2 * ‖ξ‖ ^ 2) / (τ * b) = -(kappa ^ 2 * (b * ‖ξ‖ ^ 2)) / τ := by
    unfold kappa
    field_simp
  have h3 : wt τ * (π / (τ * b)) =
      kappa * (Pot.A * τ ^ 4 / 120 - Pot.B * τ) := by
    have hτ0 : τ ≠ 0 := hτ.1.ne'
    unfold wt kappa
    field_simp
  rw [h2, ← mul_assoc, ← Complex.ofReal_mul, h3, ← Complex.ofReal_mul]

end LJ
