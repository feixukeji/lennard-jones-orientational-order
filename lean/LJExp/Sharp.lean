import LJExp.Defs
import LJLow.ProofPress

/-!
# The constant of the sharp pair

`P.cst = 2 g_t` for every sharp pair `P` at spacing `ℓ_t`.  Hence `(siteSum + P.cst) / 2 = μ_t`.
-/

open MeasureTheory Set Filter Topology
open scoped Real ENNReal FourierTransform

namespace LJ.Low

open LJ
open OAI.SharpPlanar (b b_pos b_sq hexNat Node hexNode)

namespace Ker

variable (K : Ker)

/-- For a nonnegative transform the lattice sum is at least the term at frequency zero. -/
theorem poisson_ge (hk : ∀ ξ, 0 ≤ K.k ξ) {ℓ : ℝ} (hℓ : 0 < ℓ) {D r : ℝ} (hr : 2 < r) (hdec : ∀ x, |K.F x| ≤ D * dcy r x) :
    (ℓ ^ 2 * b)⁻¹ * K.k 0 ≤ ∑' p : ℤ × ℤ, K.F (triPoint ℓ p) := by
  obtain ⟨z, hz⟩ : ∃ z : Plane, z = 0 := ⟨0, rfl⟩
  have hb := b_pos
  have hsb := sqrt_b_pos
  set t := ℓ * Real.sqrt b with ht
  have ht0 : 0 < t := mul_pos hℓ hsb
  have ht2 : t ^ 2 = ℓ ^ 2 * b := by rw [ht, mul_pow, Real.sq_sqrt hb.le]
  set B := tbasis t ht0.ne' with hB
  have hs : Summable fun p : ℤ × ℤ => |K.F (z - triPoint ℓ p)| :=
    Summable.of_nonneg_of_le (fun p => abs_nonneg _) (fun p => hdec _)
      ((summable_dcy hℓ hr z).mul_left D)
  obtain ⟨D1, hD1, hav⟩ := K.abs_av_le
  -- the identity for the cut functions
  have key : ∀ ε, 0 < ε → ε ≤ 1 → ((∑' p : ℤ × ℤ, K.cut ε (z - triPoint ℓ p) : ℝ) : ℂ) =
      ((covol B)⁻¹ : ℝ) * ∑' q : Fin 2 → ℤ,
        Complex.exp (2 * π * Complex.I * (inner ℝ z (dvec B q) : ℝ)) * (K.av ε (dvec B q) : ℂ) := by
    intro ε hε hε1
    obtain ⟨E, hE, he⟩ := exp_le_decay hε 2
    have h1 : QuadDecay fun x => (K.cut ε x : ℂ) := by
      refine ⟨(∫ ξ, |K.k ξ|) * E, fun x => ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs]
      unfold cut
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_div_assoc]
      exact mul_le_mul (K.abs_F_le x) (he _ (sq_nonneg _)) (Real.exp_pos _).le
        (integral_nonneg fun _ => abs_nonneg _)
    have h2 : QuadDecay (𝓕 fun x => (K.cut ε x : ℂ)) := ⟨D1, fun ξ => by
      rw [K.fourier_cut hε, Complex.norm_real, Real.norm_eq_abs]; exact hav ε hε.le hε1 ξ⟩
    have h3 : Continuous fun x => (K.cut ε x : ℂ) :=
      Complex.continuous_ofReal.comp (K.continuous_F.mul (by fun_prop))
    have h4 := (poisson_lattice B _ h3 h1 h2 z).2.2
    simp_rw [K.fourier_cut hε] at h4
    rw [← h4, Complex.ofReal_tsum, ← Local.negPair.tsum_eq]
    refine tsum_congr fun n => ?_
    rw [hB, lvec_tri hℓ, sub_eq_add_neg]
  -- limits
  have h01 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds (one_pos (α := ℝ)))]
      with ε h0 h1
    exact ⟨h0, h1⟩
  have l1 : Tendsto (fun ε => ∑' p : ℤ × ℤ, K.cut ε (z - triPoint ℓ p)) (𝓝[>] 0)
      (𝓝 (∑' p : ℤ × ℤ, K.F (z - triPoint ℓ p))) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun p => ?_) ?_
    · have h1 : Continuous fun ε => K.cut ε (z - triPoint ℓ p) := by unfold cut; fun_prop
      have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [cut] using h2
    · filter_upwards [h01] with ε hε p
      unfold cut
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [Real.exp_le_one_iff]
      nlinarith [hε.1, sq_nonneg ‖z - triPoint ℓ p‖]
  have hsum : Summable fun q : Fin 2 → ℤ => D1 / (1 + ‖dvec B q‖ ^ 2) ^ 2 := by
    have h1 : QuadDecay fun ξ : Plane => ((D1 / (1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) := ⟨D1, fun ξ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]⟩
    have h2 := (summable_dvec B h1).norm
    refine h2.congr fun q => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have l2 : Tendsto (fun ε => ∑' q : Fin 2 → ℤ,
      Complex.exp (2 * π * Complex.I * (inner ℝ z (dvec B q) : ℝ)) * (K.av ε (dvec B q) : ℂ))
      (𝓝[>] 0) (𝓝 (∑' q : Fin 2 → ℤ,
        Complex.exp (2 * π * Complex.I * (inner ℝ z (dvec B q) : ℝ)) * (K.k (dvec B q) : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun q => ?_) ?_
    · exact ((Complex.continuous_ofReal.tendsto _).comp (K.tendsto_av _)).const_mul _
    · filter_upwards [h01] with ε hε q
      have e : (2 * π * Complex.I * (inner ℝ z (dvec B q) : ℝ) : ℂ) =
          ((2 * π * inner ℝ z (dvec B q) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [norm_mul, e, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hav ε hε.1.le hε.2 _
  have l3 := l2.const_mul (((covol B)⁻¹ : ℝ) : ℂ)
  have l4 := (Complex.continuous_ofReal.tendsto _).comp l1
  have l5 := tendsto_nhds_unique (l4.congr' (h01.mono fun ε hε => key ε hε.1 hε.2)) l3
  have h0 : dvec B 0 = 0 := by
    have : icast 0 = 0 := by funext i; simp [icast]
    rw [dvec, this, Matrix.mulVec_zero]; rfl
  have hS : Summable fun q : Fin 2 → ℤ => K.k (dvec B q) := by
    refine Summable.of_nonneg_of_le (fun q => hk _) (fun q => (le_abs_self _).trans ?_) hsum
    exact le_of_tendsto (K.tendsto_av _).abs (h01.mono fun ε hε => hav ε hε.1.le hε.2 _)
  have e1 : (∑' q : Fin 2 → ℤ, Complex.exp (2 * π * Complex.I * (inner ℝ z (dvec B q) : ℝ)) * (K.k (dvec B q) : ℂ)) =
      ((∑' q : Fin 2 → ℤ, K.k (dvec B q) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun q => ?_
    rw [hz, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  rw [e1] at l5
  have l6 : ∑' p : ℤ × ℤ, K.F (z - triPoint ℓ p) = (covol B)⁻¹ * ∑' q : Fin 2 → ℤ, K.k (dvec B q) := by exact_mod_cast l5
  have l7 : ∑' p : ℤ × ℤ, K.F (triPoint ℓ p) = ∑' p : ℤ × ℤ, K.F (z - triPoint ℓ p) :=
    tsum_congr fun p => by rw [hz, zero_sub, K.F_neg]
  rw [l7, l6, hB, covol_tbasis, ht2, ← hB]
  have h1 := hS.le_tsum 0 fun q _ => hk _
  rw [h0] at h1
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

end Ker

/-- The lattice sum at other spacings. -/
lemma SPair.siteSum_ge {m n ℓ : ℝ} (S : SPair m n ℓ) (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) {l : ℝ} (hl : 0 < l) :
    (l ^ 2 * b)⁻¹ * S.K.k 0 - S.K.F 0 ≤ siteSum m n l := by
  obtain ⟨D, -, h⟩ := S.decay hn hm hℓ
  have h1 := S.K.poisson_ge S.kpos hl hn h
  have hs : Summable fun p : ℤ × ℤ => S.K.F (triPoint l p) :=
    Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => h _) ((summable_dcy_zero hl hn).mul_left D))
  rw [Local.tsum_split_zero hs, triPoint_zero'] at h1
  have hV : Summable fun p : ℤ × ℤ => Gen.V m n ‖triPoint l p‖ := by
    refine (summable_V hn hm hl 0).congr fun p => ?_
    rw [zero_sub, norm_neg]
  have h3 : ∑' p : NZ, S.K.F (triPoint l p.1) ≤ siteSum m n l :=
    Summable.tsum_le_tsum (fun p => S.le _ (triPoint_ne_zero hl p.2)) (hs.subtype _) (hV.subtype _)
  linarith

end LJ.Low

namespace LJ.Exp

open LJ LJ.Low
open OAI.SharpPlanar (b b_pos b_sq)

set_option linter.unusedSectionVars false

section
variable {m n : ℝ} (hn : 2 < n) (hm : n < m)
include hn hm

lemma ell_pos {t : ℝ} (ht : 0 < t) : 0 < ell m n t := mul_pos (Gen.spacing_pos hn hm) (Real.rpow_pos_of_pos ht _)

lemma ell_le {t : ℝ} (ht : 1 ≤ t) : ell m n t ≤ Gen.spacing m n :=
  mul_le_of_le_one_right (Gen.spacing_pos hn hm).le (Real.rpow_le_one_of_one_le_of_nonpos ht (by
    have : 0 < 1 / n := by positivity
    linarith))

lemma abs_e : |Gen.e m n| = 1 / 2 * (Gen.spacing m n ^ (-n) * Gen.Z n) ∧ 0 < |Gen.e m n| := by
  obtain ⟨-, -, -, h1, h2⟩ := Gen.spacingFacts m n hn hm
  refine ⟨?_, abs_pos.mpr h2.ne⟩
  rw [abs_of_neg h2, h1]; ring

/-- `e_t` is the energy per particle of `ℓ_t A₂`. -/
lemma latEnergy_ell {t : ℝ} (ht : 0 < t) : Gen.latEnergy m n (ell m n t) = eT m n t := by
  have ha := Gen.spacing_pos hn hm
  have hn0 : n ≠ 0 := by linarith
  rw [Gen.latEnergy_eq hn hm (ell_pos hn hm ht), ← (abs_e hn hm).1]
  unfold eT ell Gen.V
  rw [mul_div_cancel_left₀ _ ha.ne', ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le,
    show -(1 / n) * -m = m / n by ring, show -(1 / n) * -n = 1 by field_simp, Real.rpow_one]

lemma hasDerivAt_eT {t : ℝ} (ht : 0 < t) :
    HasDerivAt (eT m n) (|Gen.e m n| * ((m * t ^ (m / n - 1) - m) / (m - n))) t := by
  have hn0 : n ≠ 0 := by linarith
  have h1 := (((Real.hasDerivAt_rpow_const (p := m / n) (Or.inl ht.ne')).const_mul n).sub ((hasDerivAt_id t).const_mul m)).div_const (m - n)
  refine (h1.const_mul |Gen.e m n|).congr_deriv ?_
  congr 2
  field_simp

lemma gT_eq {t : ℝ} (ht : 0 < t) : gT m n t = |Gen.e m n| * (n * m / 2) * (t ^ (m / n) - t) / (m - n) := by
  unfold gT
  rw [(hasDerivAt_eT hn hm ht).deriv, Real.rpow_sub_one ht.ne']
  field_simp

lemma muT_eq {t : ℝ} (ht : 0 < t) :
    muT m n t = |Gen.e m n| * (n * (1 + m / 2) * t ^ (m / n) - m * (1 + n / 2) * t) / (m - n) := by
  unfold muT
  rw [gT_eq hn hm ht]; unfold eT; ring

omit hn hm in
lemma rT_eq_rhoL (t : ℝ) : rT m n t = rhoL (ell m n t) := by
  unfold rT rhoL
  rw [inv_eq_one_div, div_eq_div_iff_comm]
  by_cases h : ell m n t = 0
  · simp [h]
  · field_simp

omit hn hm in
lemma rT_eq {t : ℝ} (ht : 0 < t) : rT m n t = rT m n 1 * t ^ (2 / n) := by
  have h1 : (t ^ (-(1 / n))) ^ 2 = (t ^ (2 / n))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le]; congr 1; push_cast; ring
  unfold rT ell
  rw [Real.one_rpow, mul_one, mul_pow, h1, ← mul_assoc, mul_inv, inv_inv]

/-- The constant of a sharp pair at spacing `ℓ_t`. -/
theorem cst_eq {t : ℝ} (ht : 0 < t) (P : SPair m n (ell m n t)) : P.cst = 2 * gT m n t := by
  have hb := b_pos
  have ha := Gen.spacing_pos hn hm
  have hℓ := ell_pos hn hm ht
  have hn0 : n ≠ 0 := by linarith
  set c : ℝ := (Gen.spacing m n ^ 2 * b)⁻¹ * P.K.k 0 with hc
  have e1 : ∀ s : ℝ, 0 < s → (ell m n s ^ 2 * b)⁻¹ * P.K.k 0 = c * s ^ (2 / n) := fun s hs => by
    have h1 : (s ^ (-(1 / n))) ^ 2 = (s ^ (2 / n))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le, ← Real.rpow_neg hs.le]; congr 1; push_cast; ring
    have h2 := (Real.rpow_pos_of_pos hs (2 / n)).ne'
    rw [hc]; unfold ell; rw [mul_pow, h1]; field_simp
  have e2 : ∀ s : ℝ, 0 < s → siteSum m n (ell m n s) = 2 * eT m n s := fun s hs => by
    rw [← latEnergy_ell hn hm hs]; unfold siteSum Gen.latEnergy; ring
  have hc1 : P.cst = c * t ^ (2 / n) := e1 t ht
  -- the function with a minimum at `t`
  set G : ℝ → ℝ := fun s => 2 * eT m n s - c * s ^ (2 / n) with hG
  have hmin : IsLocalMin G t := by
    filter_upwards [lt_mem_nhds ht] with s hs
    have h1 := P.siteSum_ge hn hm hℓ (ell_pos hn hm hs)
    have h2 := P.siteSum_eq hn hm hℓ
    rw [e1 s hs, e2 s hs] at h1
    rw [e2 t ht, hc1] at h2
    simp only [hG]; linarith
  have hd := ((hasDerivAt_eT hn hm ht).const_mul 2).sub ((Real.hasDerivAt_rpow_const (p := 2 / n) (Or.inl ht.ne')).const_mul c)
  have h0 := hmin.hasDerivAt_eq_zero hd
  rw [hc1]
  unfold gT
  rw [(hasDerivAt_eT hn hm ht).deriv]
  rw [Real.rpow_sub_one ht.ne' (2 / n)] at h0
  have h3 : c * (2 / n * (t ^ (2 / n) / t)) = 2 * (|Gen.e m n| * ((m * t ^ (m / n - 1) - m) / (m - n))) := by linarith
  have h4 : c * t ^ (2 / n) = n / 2 * t * (c * (2 / n * (t ^ (2 / n) / t))) := by field_simp
  rw [h4, h3]; ring

lemma half_sum {t : ℝ} (ht : 0 < t) (P : SPair m n (ell m n t)) : (siteSum m n (ell m n t) + P.cst) / 2 = muT m n t := by
  have h : siteSum m n (ell m n t) = 2 * eT m n t := by
    rw [← latEnergy_ell hn hm ht]; unfold siteSum Gen.latEnergy; ring
  rw [h, cst_eq hn hm ht P]; unfold muT; ring

/-! ### Monotonicity -/

lemma gT_nonneg {t : ℝ} (ht : 1 ≤ t) : 0 ≤ gT m n t := by
  rw [gT_eq hn hm (by linarith)]
  have h1 : t ≤ t ^ (m / n) := by
    conv_lhs => rw [← Real.rpow_one t]
    exact Real.rpow_le_rpow_of_exponent_le ht ((one_le_div (by linarith)).mpr hm.le)
  have : 0 ≤ t ^ (m / n) - t := sub_nonneg.mpr h1
  have : 0 < m - n := by linarith
  have : 0 < n * m / 2 := by nlinarith
  positivity

lemma hasDerivAt_muT {t : ℝ} (ht : 0 < t) :
    HasDerivAt (muT m n) (|Gen.e m n| * (m * (1 + m / 2) * t ^ (m / n - 1) - m * (1 + n / 2)) / (m - n)) t := by
  have hn0 : n ≠ 0 := by linarith
  have h1 := ((((Real.hasDerivAt_rpow_const (p := m / n) (Or.inl ht.ne')).const_mul (n * (1 + m / 2))).sub
    ((hasDerivAt_id t).const_mul (m * (1 + n / 2)))).const_mul |Gen.e m n|).div_const (m - n)
  have h2 : HasDerivAt (muT m n) (|Gen.e m n| * (n * (1 + m / 2) * (m / n * t ^ (m / n - 1)) - m * (1 + n / 2) * 1) / (m - n)) t := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with s hs
    exact muT_eq hn hm hs
  refine h2.congr_deriv ?_
  congr 3
  · field_simp
  · ring

/-- `μ_t` increases at a positive rate. -/
lemma muT_rate {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) : |Gen.e m n| * (m / 2) * (t - s) ≤ muT m n t - muT m n s := by
  have hmn : 0 < m - n := by linarith
  have he := (abs_e hn hm).2
  have hd : ∀ x ∈ Icc s t, HasDerivAt (muT m n) (|Gen.e m n| * (m * (1 + m / 2) * x ^ (m / n - 1) - m * (1 + n / 2)) / (m - n)) x :=
    fun x hx => hasDerivAt_muT hn hm (by linarith [hx.1])
  refine (convex_Icc s t).mul_sub_le_image_sub_of_le_deriv (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) (fun x hx => ?_) s (left_mem_Icc.mpr hst) t
    (right_mem_Icc.mpr hst) hst
  have hx' := interior_subset hx
  rw [(hd x hx').deriv, le_div_iff₀ hmn, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ he.le
  have h1 : 1 ≤ x ^ (m / n - 1) := Real.one_le_rpow (hs.trans hx'.1) (by
    rw [sub_nonneg]; exact (one_le_div (by linarith)).mpr hm.le)
  have h2 : 0 ≤ m * (1 + m / 2) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

lemma muT_one : muT m n 1 = Gen.e m n := by
  have hmn : m - n ≠ 0 := by linarith
  obtain ⟨-, -, -, -, h2⟩ := Gen.spacingFacts m n hn hm
  rw [muT_eq hn hm one_pos, Real.one_rpow, abs_of_neg h2]
  field_simp
  ring

/-- For `μ > e` there is a unique `t₀ > 1` with `μ_{t₀} = μ`. -/
theorem exists_unique_t {μ : ℝ} (hμ : Gen.e m n < μ) : ∃! t, 1 < t ∧ muT m n t = μ := by
  have hc : 0 < |Gen.e m n| * (m / 2) := mul_pos (abs_e hn hm).2 (by linarith)
  have hinj : ∀ s t, 1 < s → 1 < t → muT m n s = muT m n t → s ≤ t := fun s t hs ht h => by
    by_contra hlt
    push Not at hlt
    have h1 := muT_rate hn hm ht.le hlt.le
    rw [h, sub_self] at h1
    linarith [mul_pos hc (sub_pos.mpr hlt)]
  set T : ℝ := 1 + (μ - Gen.e m n) / (|Gen.e m n| * (m / 2)) with hT
  have hT1 : 1 < T := by have : 0 < (μ - Gen.e m n) / (|Gen.e m n| * (m / 2)) := div_pos (by linarith) hc
                         linarith
  have h2 : μ ≤ muT m n T := by
    have h1 := muT_rate hn hm le_rfl hT1.le
    rw [muT_one hn hm, hT, add_sub_cancel_left, mul_div_cancel₀ _ hc.ne'] at h1
    linarith
  have hcont : ContinuousOn (muT m n) (Icc 1 T) := fun x hx =>
    (hasDerivAt_muT hn hm (by linarith [hx.1])).continuousAt.continuousWithinAt
  obtain ⟨t, ht, h3⟩ := intermediate_value_Icc hT1.le hcont ⟨by rw [muT_one hn hm]; exact hμ.le, h2⟩
  have ht1 : 1 < t := lt_of_le_of_ne ht.1 fun h => by rw [← h, muT_one hn hm] at h3; linarith
  exact ⟨t, ⟨ht1, h3⟩, fun s ⟨hs, h4⟩ => le_antisymm (hinj s t hs ht1 (h4.trans h3.symm)) (hinj t s ht1 hs (h3.trans h4.symm))⟩

lemma rT_pos {t : ℝ} (ht : 0 < t) : 0 < rT m n t := by
  have := ell_pos hn hm ht
  unfold rT; positivity

/-- `r_t` has a bounded rate of increase. -/
lemma rT_rate {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) : rT m n t - rT m n s ≤ rT m n 1 * (t - s) := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hn2 : 2 / n ≤ 1 := (div_le_one (by linarith)).mpr hn.le
  rw [rT_eq hs0, rT_eq ht0, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (rT_pos hn hm one_pos).le
  have h1 : (t / s) ^ (2 / n) ≤ t / s := by
    conv_rhs => rw [← Real.rpow_one (t / s)]
    exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hs0).mpr hst) hn2
  have h2 : s ^ (2 / n) ≤ s := by
    conv_rhs => rw [← Real.rpow_one s]
    exact Real.rpow_le_rpow_of_exponent_le hs hn2
  have h3 := Real.rpow_pos_of_pos hs0 (2 / n)
  rw [Real.div_rpow ht0.le hs0.le, div_le_div_iff₀ h3 hs0] at h1
  have h4 : 0 ≤ t - s := by linarith
  have h5 : (t ^ (2 / n) - s ^ (2 / n)) * s ≤ (t - s) * s := by nlinarith [mul_le_mul_of_nonneg_left h2 h4]
  exact le_of_mul_le_mul_right h5 hs0

/-- `p_t ≥ r_s (μ_t - e_s)`: the zero-temperature pressure is a maximum. -/
lemma pT_max {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) : rT m n s * (muT m n t - eT m n s) ≤ pT m n t := by
  have hn0 : 0 < n := by linarith
  set φ : ℝ → ℝ := fun x => x ^ (2 / n) * (muT m n t - eT m n x) with hφ
  have hd : ∀ x ∈ Icc s t, HasDerivAt φ (2 / n * x ^ (2 / n - 1) * (muT m n t - muT m n x)) x := fun x hx => by
    have hx0 : 0 < x := by linarith [hx.1]
    have h1 := (Real.hasDerivAt_rpow_const (p := 2 / n) (Or.inl hx0.ne')).mul ((hasDerivAt_eT hn hm hx0).const_sub (muT m n t))
    refine h1.congr_deriv ?_
    have h2 : muT m n x = eT m n x + n / 2 * x * (|Gen.e m n| * ((m * x ^ (m / n - 1) - m) / (m - n))) := by
      unfold muT gT; rw [(hasDerivAt_eT hn hm hx0).deriv]
    rw [h2, Real.rpow_sub_one hx0.ne' (2 / n)]
    field_simp
    ring
  have hmono : MonotoneOn φ (Icc s t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s t) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    have h1 := muT_rate hn hm (hs.trans hx'.1) hx'.2
    have h2 : 0 ≤ |Gen.e m n| * (m / 2) * (t - x) := mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) (by linarith [hx'.2])
    have h3 : 0 ≤ x ^ (2 / n - 1) := Real.rpow_nonneg (by linarith [hx'.1]) _
    exact mul_nonneg (mul_nonneg (by positivity) h3) (by linarith)
  have h1 := hmono (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst
  have h2 := mul_le_mul_of_nonneg_left h1 (rT_pos hn hm one_pos).le
  simp only [hφ] at h2
  rw [← mul_assoc, ← mul_assoc, ← rT_eq (by linarith), ← rT_eq (by linarith)] at h2
  refine h2.trans (le_of_eq ?_)
  unfold pT muT; ring

end

end LJ.Exp
