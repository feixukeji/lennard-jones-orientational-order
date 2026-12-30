import LJ.Gen.Weight
import LJ.Radial

/-!
# Radial functions with a radial transform, and mixtures of them

`IsRad f g`: the function `x ↦ f(b|x|²)` on the plane is continuous and integrable, with integrable
Fourier transform `ξ ↦ g(b|ξ|²)`.
-/

open MeasureTheory Set Filter Topology
open scoped Real FourierTransform

namespace LJ

open OAI.SharpPlanar (b b_pos b_sq hexNat h Node)

structure IsRad (f g : ℝ → ℝ) : Prop where
  cont : Continuous fun x : Plane => f (b * ‖x‖ ^ 2)
  int_f : Integrable fun x : Plane => f (b * ‖x‖ ^ 2)
  int_g : Integrable fun x : Plane => g (b * ‖x‖ ^ 2)
  fourier : ∀ ξ : Plane, 𝓕 (fun x : Plane => (f (b * ‖x‖ ^ 2) : ℂ)) ξ = (g (b * ‖ξ‖ ^ 2) : ℂ)

lemma arg_nonneg (x : Plane) : 0 ≤ b * ‖x‖ ^ 2 := mul_nonneg b_pos.le (sq_nonneg _)

lemma RadialPair.isRad (P : RadialPair) : IsRad P.f P.g where
  cont := P.continuous_f.comp (by fun_prop)
  int_f := P.integrable_fx.re.congr (Eventually.of_forall fun x => by simp [RadialPair.fx])
  int_g := by
    have := P.integrable_fourier_fx
    rw [P.fourier_fx] at this
    exact this.re.congr (Eventually.of_forall fun x => by simp)
  fourier := P.fourier

namespace IsRad

variable {f g f₁ g₁ : ℝ → ℝ}

lemma congr (h : IsRad f g) (hf : ∀ s, 0 ≤ s → f s = f₁ s) (hg : ∀ s, 0 ≤ s → g s = g₁ s) :
    IsRad f₁ g₁ := by
  have e1 : (fun x : Plane => f (b * ‖x‖ ^ 2)) = fun x => f₁ (b * ‖x‖ ^ 2) :=
    funext fun x => hf _ (arg_nonneg x)
  have e2 : (fun x : Plane => g (b * ‖x‖ ^ 2)) = fun x => g₁ (b * ‖x‖ ^ 2) :=
    funext fun x => hg _ (arg_nonneg x)
  refine ⟨e1 ▸ h.cont, e1 ▸ h.int_f, e2 ▸ h.int_g, fun ξ => ?_⟩
  have e3 : (fun x : Plane => (f₁ (b * ‖x‖ ^ 2) : ℂ)) = fun x => (f (b * ‖x‖ ^ 2) : ℂ) :=
    funext fun x => by rw [hf _ (arg_nonneg x)]
  rw [e3, h.fourier, hg _ (arg_nonneg ξ)]

lemma smul (h : IsRad f g) (c : ℝ) : IsRad (fun s => c * f s) (fun s => c * g s) where
  cont := continuous_const.mul h.cont
  int_f := h.int_f.const_mul c
  int_g := h.int_g.const_mul c
  fourier ξ := by
    have e : (fun x : Plane => ((c * f (b * ‖x‖ ^ 2) : ℝ) : ℂ)) =
        fun x => (c : ℂ) * (f (b * ‖x‖ ^ 2) : ℂ) := funext fun x => by push_cast; ring
    rw [e, fourier_const_mul', h.fourier]; push_cast; ring

lemma add (h : IsRad f g) (h₁ : IsRad f₁ g₁) :
    IsRad (fun s => f s + f₁ s) (fun s => g s + g₁ s) where
  cont := h.cont.add h₁.cont
  int_f := h.int_f.add h₁.int_f
  int_g := h.int_g.add h₁.int_g
  fourier ξ := by
    have e : (fun x : Plane => ((f (b * ‖x‖ ^ 2) + f₁ (b * ‖x‖ ^ 2) : ℝ) : ℂ)) =
        fun x => (f (b * ‖x‖ ^ 2) : ℂ) + (f₁ (b * ‖x‖ ^ 2) : ℂ) := funext fun x => by push_cast; ring
    have i1 : Integrable fun x : Plane => (f (b * ‖x‖ ^ 2) : ℂ) := h.int_f.ofReal
    have i2 : Integrable fun x : Plane => (f₁ (b * ‖x‖ ^ 2) : ℂ) := h₁.int_f.ofReal
    rw [e, OAI.SharpPlanar.fourier_add_integrable i1 i2, h.fourier, h₁.fourier]
    push_cast; ring

/-- Mixtures. -/
lemma mix {μ : Measure ℝ} [SFinite μ] {f g : ℝ → ℝ → ℝ} (h : ∀ᵐ a ∂μ, IsRad (f a) (g a))
    (hf : Integrable (fun z : ℝ × Plane => f z.1 (b * ‖z.2‖ ^ 2)) (μ.prod volume))
    (hg : Integrable (fun z : ℝ × Plane => g z.1 (b * ‖z.2‖ ^ 2)) (μ.prod volume))
    (hm : ∀ s, 0 ≤ s → AEStronglyMeasurable (fun a => f a s) μ) {B : ℝ → ℝ} (hB : Integrable B μ)
    (hb : ∀ s, 0 ≤ s → ∀ᵐ a ∂μ, |f a s| ≤ B a) :
    IsRad (fun s => ∫ a, f a s ∂μ) (fun y => ∫ a, g a y ∂μ) where
  cont := continuous_of_dominated (F := fun (x : Plane) a => f a (b * ‖x‖ ^ 2)) (bound := B)
    (fun x => hm _ (arg_nonneg x)) (fun x => hb _ (arg_nonneg x)) hB (h.mono fun a ha => ha.cont)
  int_f := hf.integral_prod_right
  int_g := hg.integral_prod_right
  fourier ξ := by
    set e : Plane → ℂ := fun x => Complex.exp ((↑(-2 * π * inner ℝ x ξ) : ℂ) * Complex.I) with he
    have hec : Continuous e := by rw [he]; fun_prop
    have h1 : Integrable (fun z : ℝ × Plane => e z.2 * (f z.1 (b * ‖z.2‖ ^ 2) : ℂ))
        (μ.prod volume) := by
      have hfc : Integrable (fun z : ℝ × Plane => (f z.1 (b * ‖z.2‖ ^ 2) : ℂ)) (μ.prod volume) :=
        hf.ofReal
      refine hfc.mono ?_ (Eventually.of_forall fun z => ?_)
      · exact (hec.comp continuous_snd).aestronglyMeasurable.mul hfc.aestronglyMeasurable
      · rw [norm_mul, he]
        dsimp only
        rw [norm_exp_I, one_mul]
    rw [Real.fourier_eq']
    have h2 : ∀ x : Plane, Complex.exp ((↑(-2 * π * inner ℝ x ξ) : ℂ) * Complex.I) •
        ((∫ a, f a (b * ‖x‖ ^ 2) ∂μ : ℝ) : ℂ) = ∫ a, e x * (f a (b * ‖x‖ ^ 2) : ℂ) ∂μ := fun x => by
      rw [integral_const_mul, integral_complex_ofReal, smul_eq_mul]
    simp_rw [h2]
    rw [integral_integral_swap (f := fun x a => e x * (f a (b * ‖x‖ ^ 2) : ℂ)) h1.swap,
      ← integral_complex_ofReal]
    refine integral_congr_ae (h.mono fun a ha => ?_)
    have h3 := ha.fourier ξ
    rw [Real.fourier_eq'] at h3
    exact h3

/-! ### Scaling -/

/-- `x ↦ f(|x|²/a²)`. -/
noncomputable def fn (f : ℝ → ℝ) (a : ℝ) (x : Plane) : ℝ := f (‖x‖ ^ 2 / a ^ 2)

variable {a : ℝ}

lemma fn_smul (ha : 0 < a) (x : Plane) : fn f a ((a * Real.sqrt b) • x) = f (b * ‖x‖ ^ 2) := by
  have hs : Real.sqrt b ^ 2 = b := Real.sq_sqrt b_pos.le
  have h0 : 0 ≤ a * Real.sqrt b := mul_nonneg ha.le (Real.sqrt_nonneg _)
  unfold fn
  rw [norm_smul, Real.norm_of_nonneg h0, mul_pow, mul_pow, hs]
  congr 1
  field_simp

lemma continuous_fn (h : IsRad f g) (ha : 0 < a) : Continuous (fn f a) := by
  have hR := (RadialPair.scale_pos ha).ne'
  have h1 := h.cont.comp (continuous_const_smul (a * Real.sqrt b)⁻¹)
  refine h1.congr fun x => ?_
  have h2 := fn_smul (f := f) ha ((a * Real.sqrt b)⁻¹ • x)
  rw [smul_inv_smul₀ hR] at h2
  exact h2.symm

lemma integrable_fn (h : IsRad f g) (ha : 0 < a) : Integrable (fn f a) :=
  (integrable_comp_smul_iff volume (fn f a) (RadialPair.scale_pos ha).ne').mp
    (h.int_f.congr (Eventually.of_forall fun x => (fn_smul ha x).symm))

lemma fourier_fn (h : IsRad f g) (ha : 0 < a) (ξ : Plane) : 𝓕 (fun x : Plane => (fn f a x : ℂ)) ξ =
    ((a ^ 2 * b * g (a ^ 2 * b ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  set R := a * Real.sqrt b with hR
  have hR0 : 0 < R := RadialPair.scale_pos ha
  have hs : Real.sqrt b ^ 2 = b := Real.sq_sqrt b_pos.le
  have hR2 : R ^ 2 = a ^ 2 * b := by rw [hR, mul_pow, hs]
  have h1 := h.fourier (R • ξ)
  rw [Real.fourier_eq'] at h1
  set F : Plane → ℂ := fun x =>
    Complex.exp ((↑(-2 * π * inner ℝ x ξ) : ℂ) * Complex.I) • (fn f a x : ℂ) with hF
  have h2 : (∫ x : Plane, Complex.exp ((↑(-2 * π * inner ℝ x (R • ξ)) : ℂ) * Complex.I) •
      (f (b * ‖x‖ ^ 2) : ℂ)) = ∫ x : Plane, F (R • x) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hF]
    rw [fn_smul ha x, inner_smul_left, inner_smul_right]
    simp
  rw [h2, Measure.integral_comp_smul volume F R] at h1
  have hd : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  rw [hd, abs_of_pos (inv_pos.mpr (pow_pos hR0 2))] at h1
  rw [Real.fourier_eq']
  have h3 : (∫ x : Plane, F x) = ((R ^ 2 : ℝ) : ℂ) * (g (b * ‖R • ξ‖ ^ 2) : ℂ) := by
    rw [← h1, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (pow_pos hR0 2).ne', Complex.ofReal_one, one_mul]
  change (∫ x : Plane, F x) = _
  have e : b * ‖R • ξ‖ ^ 2 = a ^ 2 * b ^ 2 * ‖ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hR0.le, mul_pow R ‖ξ‖ 2, hR2]; ring
  rw [h3, e, hR2, ← Complex.ofReal_mul]

lemma integrable_fourier_fn (h : IsRad f g) (ha : 0 < a) :
    Integrable (𝓕 (fun x : Plane => (fn f a x : ℂ))) := by
  set R := a * Real.sqrt b with hR
  have hR0 : 0 < R := RadialPair.scale_pos ha
  have hs : Real.sqrt b ^ 2 = b := Real.sq_sqrt b_pos.le
  have hR2 : R ^ 2 = a ^ 2 * b := by rw [hR, mul_pow, hs]
  have h2 := ((integrable_comp_smul_iff volume
    (fun ξ : Plane => (g (b * ‖ξ‖ ^ 2) : ℂ)) hR0.ne').mpr h.int_g.ofReal).const_mul
      ((a ^ 2 * b : ℝ) : ℂ)
  refine h2.congr (Eventually.of_forall fun ξ => ?_)
  have e : b * ‖R • ξ‖ ^ 2 = a ^ 2 * b ^ 2 * ‖ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hR0.le, mul_pow R ‖ξ‖ 2, hR2]; ring
  dsimp only
  rw [h.fourier_fn ha ξ, e, ← Complex.ofReal_mul]

lemma isPosDefRadial (h : IsRad f g) (ha : 0 < a) (hg : ∀ y, 0 ≤ y → 0 ≤ g y) :
    IsPosDefRadial (fn f a) where
  radial x y h := by unfold fn; rw [h]
  continuous := h.continuous_fn ha
  integrable := h.integrable_fn ha
  integrable_fourier := h.integrable_fourier_fn ha
  fourier_nonneg ξ := ⟨_, mul_nonneg (mul_nonneg (sq_nonneg a) b_pos.le) (hg _ (by positivity)),
    h.fourier_fn ha ξ⟩

/-- Decay in `s` gives decay in `|x|`. -/
lemma fn_decay (ha : 0 < a) {C q : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q)
    (h : ∀ s, 0 ≤ s → |f s| ≤ C * (1 + s) ^ (-q)) :
    ∃ C' : ℝ, ∀ x : Plane, |fn f a x| ≤ C' * (1 + ‖x‖) ^ (-(2 * q)) := by
  refine ⟨C * (2 * (1 + a ^ 2)) ^ q, fun x => ?_⟩
  have hs : 0 ≤ ‖x‖ ^ 2 / a ^ 2 := by positivity
  refine (h _ hs).trans ?_
  have hx := norm_nonneg x
  have h1 : (1 + ‖x‖) ^ 2 ≤ 2 * (1 + a ^ 2) * (1 + ‖x‖ ^ 2 / a ^ 2) := by
    have e : 2 * (1 + a ^ 2) * (1 + ‖x‖ ^ 2 / a ^ 2) =
        2 * (1 + ‖x‖ ^ 2) + 2 * (a ^ 2 + ‖x‖ ^ 2 / a ^ 2) := by field_simp; ring
    have h2 : 0 ≤ a ^ 2 + ‖x‖ ^ 2 / a ^ 2 := by positivity
    rw [e]
    nlinarith [sq_nonneg (1 - ‖x‖)]
  have h3 : (1 + ‖x‖) ^ (2 * q) ≤ (2 * (1 + a ^ 2)) ^ q * (1 + ‖x‖ ^ 2 / a ^ 2) ^ q := by
    rw [Real.rpow_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hq
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simpa using h1
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have h4 : 0 < (1 + ‖x‖ ^ 2 / a ^ 2) ^ q := Real.rpow_pos_of_pos (by positivity) _
  have h5 : 0 < (1 + ‖x‖) ^ (2 * q) := Real.rpow_pos_of_pos (by positivity) _
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ h5, inv_mul_le_iff₀ h4]
  linarith

end IsRad

end LJ
