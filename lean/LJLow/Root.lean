import LJLow.Hess
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# A smooth square root of the Fourier term

For a kernel `K ≥ 0` and `ε > 0` there is a smooth kernel `G ≥ 0` with compact support, `G² ≤ K`,
`G 0 = 0` and `∫ (K - G²) |ξ|² ≤ ε`.  The function `G.F` decays faster than any power, together with its
derivatives.  Moreover `∫ (∑ ∇G.F (x - p_i) · u_i)² dx` is the quadratic form of `-∇²(G²).F`.
-/

open MeasureTheory Set Filter Topology
open scoped Real FourierTransform Convolution ContDiff SchwartzMap

namespace LJ.Low

open LJ

/-! ### A radial bump function -/

/-- A radial bump function. -/
noncomputable def bmp (r : ℝ) (x : Plane) : ℝ := Real.smoothTransition (1 - ‖x‖ ^ 2 / r ^ 2)

lemma contDiff_bmp (r : ℝ) : ContDiff ℝ ∞ (bmp r) := by
  unfold bmp
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

lemma bmp_nonneg (r : ℝ) (x : Plane) : 0 ≤ bmp r x := Real.smoothTransition.nonneg _

lemma bmp_zero {r : ℝ} (hr : 0 < r) {x : Plane} (hx : r ≤ ‖x‖) : bmp r x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 1 ≤ ‖x‖ ^ 2 / r ^ 2 := by
    rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ hr.le hx 2
  linarith

lemma bmp_support {r : ℝ} (hr : 0 < r) : HasCompactSupport (bmp r) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) r) fun x hx => by
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact hx (bmp_zero hr (not_le.mp h).le)

lemma bmp_integrable {r : ℝ} (hr : 0 < r) : Integrable (bmp r) :=
  (contDiff_bmp r).continuous.integrable_of_hasCompactSupport (bmp_support hr)

lemma bmp_integral_pos {r : ℝ} (hr : 0 < r) : 0 < ∫ x, bmp r x :=
  (contDiff_bmp r).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (bmp_support hr)
    (fun x => bmp_nonneg r x) (x := 0) (by simp [bmp, Real.smoothTransition.one])

lemma exists_isometry {ξ η : Plane} (h : ‖ξ‖ = ‖η‖) : ∃ A : Plane ≃ₗᵢ[ℝ] Plane, A ξ = η :=
  ⟨Submodule.reflection (ℝ ∙ (ξ - η))ᗮ, Submodule.reflection_sub (F := Plane) h⟩

/-! ### The smooth square root -/

/-- The pointwise remainder is controlled by a fixed rapidly decaying
envelope. This stronger conclusion is used in the uniform symbol bound. -/
theorem exists_sqrt_weighted (K : Ker) (hk : ∀ ξ, 0 ≤ K.k ξ) {ε : ℝ} (hε : 0 < ε) : ∃ G : Ker,
    (∀ ξ, 0 ≤ G.k ξ) ∧ (∀ ξ, G.k ξ ^ 2 ≤ K.k ξ) ∧ G.k 0 = 0 ∧ ContDiff ℝ ∞ G.k ∧
      HasCompactSupport G.k ∧ (∫ ξ, (K.k ξ - G.k ξ ^ 2) * ‖ξ‖ ^ 2 ≤ ε) ∧
      ∀ ξ, (K.k ξ - G.k ξ ^ 2) * ‖ξ‖ ^ 2 ≤ ε * (K.k ξ + √(K.k ξ) * ‖ξ‖ ^ 2) := by
  have hC := K.C_nonneg
  have hc := K.c_pos
  -- the square root
  set s : Ker := ⟨fun ξ => √(K.k ξ), K.cont.sqrt, fun ξ η h => by simp only [K.rad ξ η h], √K.C, K.c / 2,
    half_pos hc, fun ξ => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hC, ← Real.exp_nat_mul]
      refine (le_abs_self _).trans ((K.bound ξ).trans (le_of_eq ?_))
      congr 2; push_cast; ring⟩ with hs
  have hs0 : ∀ ξ, 0 ≤ s.k ξ := fun ξ => Real.sqrt_nonneg _
  have hs2 : ∀ ξ, s.k ξ ^ 2 = K.k ξ := fun ξ => Real.sq_sqrt (hk ξ)
  have i1 := K.integrable_k
  have i2 : Integrable fun ξ => s.k ξ * ‖ξ‖ ^ 2 :=
    s.integrable_poly (by fun_prop) (A := 1) (j := 2) fun ξ => by rw [abs_of_nonneg (by positivity), one_mul]
  have i3 : Integrable fun ξ => K.k ξ * ‖ξ‖ ^ 2 :=
    K.integrable_poly (by fun_prop) (A := 1) (j := 2) fun ξ => by rw [abs_of_nonneg (by positivity), one_mul]
  set I1 := ∫ ξ, K.k ξ with hI1
  set I2 := ∫ ξ, s.k ξ * ‖ξ‖ ^ 2 with hI2
  have hI1' : 0 ≤ I1 := integral_nonneg hk
  have hI2' : 0 ≤ I2 := integral_nonneg fun ξ => mul_nonneg (hs0 ξ) (sq_nonneg _)
  set d := ε / (4 * (I1 + 1)) with hd
  set δ := ε / (8 * (I2 + 1)) with hδ
  have hd0 : 0 < d := by positivity
  have hδ0 : 0 < δ := by positivity
  -- the cut-off at the origin
  set κ : Plane → ℝ := fun ξ => s.k ξ * (‖ξ‖ ^ 2 / (d + ‖ξ‖ ^ 2)) with hκ
  have hq0 : ∀ ξ : Plane, 0 ≤ ‖ξ‖ ^ 2 / (d + ‖ξ‖ ^ 2) := fun ξ => by positivity
  have hq1 : ∀ ξ : Plane, ‖ξ‖ ^ 2 / (d + ‖ξ‖ ^ 2) ≤ 1 := fun ξ => by
    rw [div_le_one (by positivity)]; linarith
  have hκ0 : ∀ ξ, 0 ≤ κ ξ := fun ξ => mul_nonneg (hs0 ξ) (hq0 ξ)
  have hκs : ∀ ξ, κ ξ ≤ s.k ξ := fun ξ => mul_le_of_le_one_right (hs0 ξ) (hq1 ξ)
  have hκc : Continuous κ := s.cont.mul (Continuous.div (by fun_prop) (by fun_prop) fun ξ => by positivity)
  have hκr : ∀ ξ η : Plane, ‖ξ‖ = ‖η‖ → κ ξ = κ η := fun ξ η h => by
    simp only [hκ]; rw [s.rad ξ η h, h]
  obtain ⟨E, hE, he⟩ := exp_le_decay s.c_pos 1
  have hκb : ∀ ξ, κ ξ ≤ s.C * E / (1 + ‖ξ‖ ^ 2) := fun ξ => by
    have h1 := (le_abs_self _).trans (s.bound ξ)
    have h2 := he (‖ξ‖ ^ 2) (sq_nonneg _)
    rw [pow_one] at h2
    refine (hκs ξ).trans (h1.trans ((mul_le_mul_of_nonneg_left h2 s.C_nonneg).trans_eq ?_))
    ring
  have hκt : Tendsto κ (cocompact Plane) (𝓝 0) := by
    refine squeeze_zero hκ0 hκb ?_
    have h1 : Tendsto (fun ξ : Plane => 1 + ‖ξ‖ ^ 2) (cocompact Plane) atTop :=
      tendsto_atTop_add_const_left _ _
        ((tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := Plane)))
    exact h1.const_div_atTop _
  have hκu := hκc.uniformContinuous_of_tendsto_cocompact hκt
  obtain ⟨r, hr, hκr1⟩ := Metric.uniformContinuous_iff.mp hκu δ hδ0
  -- the truncation
  set ψ : Plane → ℝ := fun ξ => max (κ ξ - δ) 0 with hψ
  have hψc : Continuous ψ := (hκc.sub continuous_const).max continuous_const
  have hψ0 : ∀ ξ, 0 ≤ ψ ξ := fun ξ => le_max_right _ _
  have hψs : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Plane) √(s.C * E / δ)) fun ξ hξ => ?_
    rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : δ < κ ξ := by
      by_contra h
      exact hξ (max_eq_right (by linarith [not_lt.mp h]))
    have h2 := h1.trans_le (hκb ξ)
    rw [lt_div_iff₀ (by positivity)] at h2
    rw [le_div_iff₀ hδ0]
    nlinarith
  -- the convolution
  set J := ∫ x, bmp r x with hJ
  have hJ0 : 0 < J := bmp_integral_pos hr
  set g : Plane → ℝ := bmp r ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ with hg
  have hgi : ∀ ξ, Integrable fun t => bmp r t * ψ (ξ - t) := fun ξ =>
    ((contDiff_bmp r).continuous.mul (hψc.comp (by fun_prop))).integrable_of_hasCompactSupport
      ((bmp_support hr).mul_right)
  have hga : ∀ ξ, g ξ = ∫ t, bmp r t * ψ (ξ - t) := fun ξ => by
    rw [hg, convolution_def]; simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hgs : ContDiff ℝ ∞ g :=
    (bmp_support hr).contDiff_convolution_left _ (contDiff_bmp r) hψc.locallyIntegrable
  have hgc : HasCompactSupport g := (bmp_support hr).convolution _ hψs
  have hψle : ∀ ξ t, bmp r t * ψ (ξ - t) ≤ bmp r t * κ ξ := fun ξ t => by
    by_cases ht : r ≤ ‖t‖
    · rw [bmp_zero hr ht, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left (max_le ?_ (hκ0 ξ)) (bmp_nonneg r t)
      have h1 := hκr1 (a := ξ - t) (b := ξ) (by rw [dist_eq_norm]; simpa using ht)
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).2]
  have hψge : ∀ ξ t, bmp r t * (κ ξ - 2 * δ) ≤ bmp r t * ψ (ξ - t) := fun ξ t => by
    by_cases ht : r ≤ ‖t‖
    · rw [bmp_zero hr ht, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_max_left _ _)) (bmp_nonneg r t)
      have h1 := hκr1 (a := ξ - t) (b := ξ) (by rw [dist_eq_norm]; simpa using ht)
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).1]
  have hb := bmp_integrable hr
  have hg0 : ∀ ξ, 0 ≤ g ξ := fun ξ => by
    rw [hga]; exact integral_nonneg fun t => mul_nonneg (bmp_nonneg r t) (hψ0 _)
  have hg1 : ∀ ξ, g ξ ≤ J * κ ξ := fun ξ => by
    rw [hga, hJ, ← integral_mul_const]
    exact integral_mono (hgi ξ) (hb.mul_const _) (hψle ξ)
  have hg2 : ∀ ξ, J * (κ ξ - 2 * δ) ≤ g ξ := fun ξ => by
    rw [hga, hJ, ← integral_mul_const]
    exact integral_mono (hb.mul_const _) (hgi ξ) (hψge ξ)
  have hgr : ∀ ξ η : Plane, ‖ξ‖ = ‖η‖ → g ξ = g η := fun ξ η h => by
    obtain ⟨A, hA⟩ := exists_isometry h.symm
    rw [hga, hga, ← (A.measurePreserving).integral_comp A.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    have e1 : bmp r (A t) = bmp r t := by unfold bmp; rw [A.norm_map]
    have e2 : ψ (ξ - A t) = ψ (η - t) := by
      simp only [hψ]; rw [hκr (ξ - A t) (η - t) (by rw [← hA, ← map_sub, A.norm_map])]
    rw [e1, e2]
  have hG1 : ∀ ξ, J⁻¹ * g ξ ≤ κ ξ := fun ξ => by rw [inv_mul_le_iff₀ hJ0]; exact hg1 ξ
  have hG0 : ∀ ξ, 0 ≤ J⁻¹ * g ξ := fun ξ => mul_nonneg (inv_pos.mpr hJ0).le (hg0 ξ)
  have hG2 : ∀ ξ, κ ξ - 2 * δ ≤ J⁻¹ * g ξ := fun ξ => by
    rw [le_inv_mul_iff₀ hJ0]; exact hg2 ξ
  have hle : ∀ ξ, (J⁻¹ * g ξ) ^ 2 ≤ K.k ξ := fun ξ => by
    rw [← hs2]; exact pow_le_pow_left₀ (hG0 ξ) ((hG1 ξ).trans (hκs ξ)) 2
  refine ⟨⟨fun ξ => J⁻¹ * g ξ, continuous_const.mul hgs.continuous, fun ξ η h => by
      simp only [hgr ξ η h], s.C, s.c, s.c_pos, fun ξ => ?_⟩, hG0, hle, ?_, contDiff_const.mul hgs,
      hgc.mul_left, ?_⟩
  · rw [abs_of_nonneg (hG0 ξ)]
    exact ((hG1 ξ).trans (hκs ξ)).trans ((le_abs_self _).trans (s.bound ξ))
  · refine le_antisymm ((hG1 0).trans (le_of_eq ?_)) (hG0 0)
    simp [hκ]
  · have h1 : ∀ ξ, (K.k ξ - (J⁻¹ * g ξ) ^ 2) * ‖ξ‖ ^ 2 ≤ 2 * d * K.k ξ + 4 * δ * (s.k ξ * ‖ξ‖ ^ 2) := by
      intro ξ
      have a1 := hG2 ξ
      have a2 := (hG1 ξ).trans (hκs ξ)
      have a3 := hG0 ξ
      have a4 := hs0 ξ
      have a5 : (s.k ξ - κ ξ) * ‖ξ‖ ^ 2 ≤ d * s.k ξ := by
        have : (s.k ξ - κ ξ) * ‖ξ‖ ^ 2 = d * s.k ξ * (‖ξ‖ ^ 2 / (d + ‖ξ‖ ^ 2)) := by
          simp only [hκ]; field_simp; ring
        rw [this]
        exact mul_le_of_le_one_right (by positivity) (hq1 ξ)
      set G := J⁻¹ * g ξ with hGd
      have a6 : K.k ξ - G ^ 2 ≤ 2 * s.k ξ * (s.k ξ - κ ξ + 2 * δ) := by
        rw [← hs2]
        have : 0 ≤ s.k ξ - G := by linarith
        nlinarith
      calc (K.k ξ - G ^ 2) * ‖ξ‖ ^ 2 ≤ 2 * s.k ξ * (s.k ξ - κ ξ + 2 * δ) * ‖ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right a6 (sq_nonneg _)
        _ = 2 * s.k ξ * ((s.k ξ - κ ξ) * ‖ξ‖ ^ 2) + 4 * δ * (s.k ξ * ‖ξ‖ ^ 2) := by ring
        _ ≤ 2 * s.k ξ * (d * s.k ξ) + 4 * δ * (s.k ξ * ‖ξ‖ ^ 2) := by gcongr
        _ = _ := by rw [← hs2]; ring
    refine ⟨?_,fun ξ => ?_⟩
    swap
    · have ha : 2 * d ≤ ε := by
        rw [hd, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      have hb : 4 * δ ≤ ε := by
        rw [hδ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      change (K.k ξ - (J⁻¹ * g ξ) ^ 2) * ‖ξ‖ ^ 2 ≤ ε * (K.k ξ + s.k ξ * ‖ξ‖ ^ 2)
      rw [mul_add ε]
      exact (h1 ξ).trans (add_le_add (mul_le_mul_of_nonneg_right ha (hk ξ))
        (mul_le_mul_of_nonneg_right hb (mul_nonneg (hs0 ξ) (sq_nonneg _))))
    have h2 : Integrable fun ξ => 2 * d * K.k ξ + 4 * δ * (s.k ξ * ‖ξ‖ ^ 2) :=
      (i1.const_mul _).add (i2.const_mul _)
    refine (integral_mono_of_nonneg (Eventually.of_forall fun ξ => ?_) h2 (Eventually.of_forall h1)).trans ?_
    · exact mul_nonneg (sub_nonneg.mpr (hle ξ)) (sq_nonneg _)
    · rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
        ← hI1, ← hI2, hd, hδ]
      have h3 : 2 * (ε / (4 * (I1 + 1))) * I1 ≤ ε / 2 := by
        rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have h4 : 4 * (ε / (8 * (I2 + 1))) * I2 ≤ ε / 2 := by
        rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith

theorem exists_sqrt (K : Ker) (hk : ∀ ξ, 0 ≤ K.k ξ) {ε : ℝ} (hε : 0 < ε) : ∃ G : Ker,
    (∀ ξ, 0 ≤ G.k ξ) ∧ (∀ ξ, G.k ξ ^ 2 ≤ K.k ξ) ∧ G.k 0 = 0 ∧ ContDiff ℝ ∞ G.k ∧
      HasCompactSupport G.k ∧ ∫ ξ, (K.k ξ - G.k ξ ^ 2) * ‖ξ‖ ^ 2 ≤ ε := by
  obtain ⟨G,h1,h2,h3,h4,h5,h6,_⟩ := exists_sqrt_weighted K hk hε
  exact ⟨G,h1,h2,h3,h4,h5,h6⟩

/-! ### Decay -/

lemma schwartz_dcy {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (φ : 𝓢(Plane, H)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C * dcy N x := by
  obtain ⟨C0, hC0, h0⟩ := φ.decay 0 0
  obtain ⟨C1, hC1, h1⟩ := φ.decay N 0
  refine ⟨2 ^ N * (C0 + C1), by positivity, fun x => ?_⟩
  have a0 := h0 x
  have a1 := h1 x
  rw [norm_iteratedFDeriv_zero] at a0 a1
  rw [pow_zero, one_mul] at a0
  have e : dcy N x = ((1 + ‖x‖) ^ N)⁻¹ := by
    unfold dcy; rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [e, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h2 : (1 + ‖x‖) ^ N ≤ 2 ^ N * (1 + ‖x‖ ^ N) := by
    have h3 : 1 + ‖x‖ ≤ 2 * max 1 ‖x‖ := by linarith [le_max_left 1 ‖x‖, le_max_right 1 ‖x‖]
    refine (pow_le_pow_left₀ (by positivity) h3 N).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total 1 ‖x‖ with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg x) N]
  calc ‖φ x‖ * (1 + ‖x‖) ^ N ≤ ‖φ x‖ * (2 ^ N * (1 + ‖x‖ ^ N)) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = 2 ^ N * (‖φ x‖ + ‖x‖ ^ N * ‖φ x‖) := by ring
    _ ≤ _ := by gcongr

/-- Rapid decay of `G.F` and its derivatives. -/
def Ker.Rapid (G : Ker) : Prop := ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Plane, |G.F x| ≤ C * dcy N x ∧
  (∀ ζ, |G.dF x ζ| ≤ C * dcy N x * ‖ζ‖) ∧
  ∀ ζ, ‖ζ‖ ≤ 1 → |G.F (x + ζ) - G.F x - G.dF x ζ| ≤ C * dcy N x * ‖ζ‖ ^ 2

/-- `dF` is the derivative along lines. -/
lemma Ker.hasDerivAt_line (G : Ker) (x ζ : Plane) :
    HasDerivAt (fun t : ℝ => G.F (x + t • ζ)) (G.dF x ζ) 0 := by
  obtain ⟨C, hC, h⟩ := G.taylor
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  have h1 : (fun t : ℝ => G.F (x + t • ζ) - G.F x - t * G.dF x ζ) =O[𝓝 0] fun t : ℝ => t ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (|bf (G.ddF x) ζ ζ / 2| + C * ‖ζ‖ ^ 3) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
    have ht1 : |t| ≤ 1 := by rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht; exact ht.le
    have h2 := h x (t • ζ)
    rw [G.dF_smul, bf_smul, norm_smul, Real.norm_eq_abs] at h2
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg t)]
    have h3 : G.F (x + t • ζ) - G.F x - t * G.dF x ζ =
        (G.F (x + t • ζ) - G.F x - t * G.dF x ζ - t ^ 2 * bf (G.ddF x) ζ ζ / 2) +
          t ^ 2 * (bf (G.ddF x) ζ ζ / 2) := by ring
    rw [h3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
    have h4 : C * (|t| * ‖ζ‖) ^ 3 ≤ C * ‖ζ‖ ^ 3 * t ^ 2 := by
      have : C * (|t| * ‖ζ‖) ^ 3 = C * ‖ζ‖ ^ 3 * t ^ 2 * |t| := by rw [← sq_abs t]; ring
      rw [this]; exact mul_le_of_le_one_right (by positivity) ht1
    linarith
  exact h1.trans_isLittleO (by simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two)

theorem Ker.rapid (G : Ker) (hs : ContDiff ℝ ∞ G.k) (hc : HasCompactSupport G.k) : G.Rapid := by
  have h1 : ContDiff ℝ ∞ fun ξ => (G.k ξ : ℂ) := Complex.ofRealCLM.contDiff.comp hs
  have h2 : HasCompactSupport fun ξ => (G.k ξ : ℂ) := hc.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  set Φ : 𝓢(Plane, ℂ) := 𝓕 (h2.toSchwartzMap h1) with hΦ
  have hF : ∀ x, Φ x = (G.F x : ℂ) := fun x => by
    rw [← G.F_fourier, hΦ, SchwartzMap.fourier_coe]; rfl
  set Φ1 := SchwartzMap.fderivCLM ℝ Plane ℂ Φ with hΦ1
  set Φ2 := SchwartzMap.fderivCLM ℝ Plane (Plane →L[ℝ] ℂ) Φ1 with hΦ2
  have hd : ∀ x ζ, Φ1 x ζ = (G.dF x ζ : ℂ) := fun x ζ => by
    have a1 : HasFDerivAt Φ (Φ1 x) x := Φ.hasFDerivAt x
    have a2 : HasDerivAt (fun t : ℝ => x + t • ζ) ζ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ζ).const_add x
    have a3 : HasDerivAt (fun t : ℝ => Φ (x + t • ζ)) (Φ1 x ζ) 0 := by
      have a1' : HasFDerivAt Φ (Φ1 x) (x + (0 : ℝ) • ζ) := by simpa using a1
      exact a1'.comp_hasDerivAt 0 a2
    have a4 := (G.hasDerivAt_line x ζ).ofReal_comp
    have a5 : (fun t : ℝ => Φ (x + t • ζ)) = fun t : ℝ => ((G.F (x + t • ζ) : ℝ) : ℂ) :=
      funext fun t => hF _
    rw [a5] at a3
    exact a3.unique a4
  intro N
  obtain ⟨C0, hC0, b0⟩ := schwartz_dcy Φ N
  obtain ⟨C1, hC1, b1⟩ := schwartz_dcy Φ1 N
  obtain ⟨C2, hC2, b2⟩ := schwartz_dcy Φ2 N
  refine ⟨C0 + C1 + C2 * 2 ^ N, by positivity, fun x => ⟨?_, fun ζ => ?_, fun ζ hζ => ?_⟩⟩
  · have a := b0 x
    rw [hF, Complex.norm_real, Real.norm_eq_abs] at a
    refine a.trans (mul_le_mul_of_nonneg_right ?_ (dcy_pos _ _).le)
    have : 0 ≤ C2 * 2 ^ N := by positivity
    linarith
  · have a := (Φ1 x).le_opNorm ζ
    rw [hd, Complex.norm_real, Real.norm_eq_abs] at a
    refine a.trans (mul_le_mul_of_nonneg_right ((b1 x).trans ?_) (norm_nonneg _))
    refine mul_le_mul_of_nonneg_right ?_ (dcy_pos _ _).le
    have : 0 ≤ C2 * 2 ^ N := by positivity
    linarith
  · -- mean value inequality, twice
    have hb : ∀ y ∈ Metric.closedBall x ‖ζ‖, ‖Φ2 y‖ ≤ C2 * 2 ^ N * dcy N x := fun y hy => by
      refine (b2 y).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC2
      have hy' : ‖y - x‖ ≤ 1 := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hy; exact hy.trans hζ
      have a := dcy_shift (Nat.cast_nonneg N) (y - x) (-x)
      rw [sub_neg_eq_add, sub_add_cancel, dcy_neg, Real.rpow_natCast] at a
      refine a.trans (mul_le_mul_of_nonneg_right ?_ (dcy_pos _ _).le)
      exact pow_le_pow_left₀ (by positivity) (by linarith) N
    set B := C2 * 2 ^ N * dcy N x with hB
    have hB0 : 0 ≤ B := mul_nonneg (by positivity) (dcy_pos _ _).le
    have hx : x ∈ Metric.closedBall x ‖ζ‖ := Metric.mem_closedBall_self (norm_nonneg _)
    have hy : x + ζ ∈ Metric.closedBall x ‖ζ‖ := by rw [Metric.mem_closedBall, dist_eq_norm]; simp
    have c1 : ∀ y ∈ Metric.closedBall x ‖ζ‖, ‖Φ1 y - Φ1 x‖ ≤ B * ‖ζ‖ := fun y hy' => by
      have := (convex_closedBall x ‖ζ‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := Φ1) (f' := fun y => Φ2 y) (C := B)
        (fun y _ => (Φ1.hasFDerivAt y).hasFDerivWithinAt) hb hx hy'
      refine this.trans (mul_le_mul_of_nonneg_left ?_ hB0)
      rwa [Metric.mem_closedBall, dist_eq_norm] at hy'
    have c2 := (convex_closedBall x ‖ζ‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := Φ) (f' := fun y => Φ1 y) (φ := Φ1 x) (C := B * ‖ζ‖)
      (fun y _ => (Φ.hasFDerivAt y).hasFDerivWithinAt) c1 hx hy
    rw [add_sub_cancel_left, hd, hF, hF, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at c2
    calc _ ≤ B * ‖ζ‖ * ‖ζ‖ := c2
      _ = C2 * 2 ^ N * dcy N x * ‖ζ‖ ^ 2 := by rw [hB]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (dcy_pos _ _).le) (sq_nonneg _)
        linarith

/-! ### The gradient terms -/

lemma integrable_dcy3 (p : Plane) : Integrable fun x : Plane => dcy (3 : ℕ) (x - p) := by
  have h1 : Integrable fun x : Plane => dcy (3 : ℕ) x := integrable_one_add_norm (by
    rw [finrank_euclideanSpace_fin]; norm_num)
  exact h1.comp_sub_right p

lemma continuous_dcy (r : ℝ) : Continuous (dcy r) := by
  unfold dcy
  exact Continuous.rpow_const (by fun_prop) fun x => Or.inl (by positivity)

lemma Ker.Rapid.integrable {G : Ker} (h : G.Rapid) : Integrable G.F := by
  obtain ⟨C, -, h1⟩ := h 3
  exact G.integrable_F (r := (3 : ℕ)) (by norm_num) fun x => (h1 x).1

lemma Ker.continuous_dF (G : Ker) (ζ : Plane) : Continuous fun x => G.dF x ζ := by
  unfold dF
  refine (continuous_of_dominated (bound := fun ξ => |G.k ξ * (2 * π * inner ℝ ζ ξ)|)
    (fun x => (G.integrable_d x ζ).aestronglyMeasurable) (fun x => Eventually.of_forall fun ξ => ?_) ?_
    (Eventually.of_forall fun ξ => by fun_prop)).neg
  · rw [Real.norm_eq_abs, ← mul_assoc, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  · refine Integrable.abs (G.integrable_poly (by fun_prop) (A := 2 * π * ‖ζ‖) (j := 1) fun ξ => ?_)
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π), pow_one, mul_assoc (2 * π)]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ζ ξ) (by positivity)

lemma bf_polar {M : Matrix (Fin 2) (Fin 2) ℝ} (hs : M.transpose = M) (a b : Plane) :
    bf M (a + b) (a + b) - bf M a a - bf M b b = 2 * bf M a b := by
  have hs' : M 1 0 = M 0 1 := congrFun (congrFun hs 0) 1
  simp only [bf_eq, hs', PiLp.add_apply]; ring

theorem Ker.grad_plancherel (G : Ker) (hr : G.Rapid) {ι : Type*} [Fintype ι] (p u : ι → Plane) :
    Integrable (fun x => (∑ i, G.dF (x - p i) (u i)) ^ 2) ∧
      ∫ x, (∑ i, G.dF (x - p i) (u i)) ^ 2 = ∑ i, ∑ j, -bf (G.sqr.ddF (p i - p j)) (u i) (u j) := by
  obtain ⟨C, hC, h⟩ := hr 3
  set D : Plane → ℝ := fun x => ∑ i, G.dF (x - p i) (u i) with hD
  set W : Plane → ℝ := fun x => ∑ i, C * dcy (3 : ℕ) (x - p i) * (‖u i‖ + ‖u i‖ ^ 2) with hW
  have hWc : Continuous W := continuous_finsetSum _ fun i _ =>
    (continuous_const.mul ((continuous_dcy _).comp (by fun_prop))).mul continuous_const
  have hW0 : ∀ x, 0 ≤ W x := fun x => Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg hC (dcy_pos _ _).le) (by positivity)
  have hWi : Integrable W := integrable_finsetSum _ fun i _ =>
    ((integrable_dcy3 (p i)).const_mul C).mul_const _
  have hWb : ∀ x, W x ≤ ∑ i, C * (‖u i‖ + ‖u i‖ ^ 2) := fun x => Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC (dcy_le_one (by norm_num) _)) (by positivity)
  have hW2 : Integrable fun x => W x ^ 2 := by
    refine (hWi.const_mul (∑ i, C * (‖u i‖ + ‖u i‖ ^ 2))).mono' (hWc.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_right (hWb x) (hW0 x)
  have hDc : Continuous D := continuous_finsetSum _ fun i _ =>
    (G.continuous_dF (u i)).comp (continuous_id.sub continuous_const)
  have hDW : ∀ x, |D x| ≤ W x := fun x => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ((h _).2.1 _).trans (mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg ‖u i‖]) (mul_nonneg hC (dcy_pos _ _).le)))
  have hDi : Integrable fun x => D x ^ 2 := by
    refine hW2.mono' (hDc.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hDW x) 2
  refine ⟨hDi, ?_⟩
  -- difference quotients
  set f : ℝ → Plane → ℝ := fun t x => ∑ i, (G.F (x - (p i - t • u i)) - G.F (x - p i)) / t with hf
  set R := ∑ i, ∑ j, -bf (G.sqr.ddF (p i - p j)) (u i) (u j) with hR
  have hfi : ∀ t : ℝ, Integrable (fun x => f t x ^ 2) ∧ ∫ x, f t x ^ 2 = ∑ i, ∑ j,
      (G.sqr.F (p i - p j + t • (-u i + u j)) - G.sqr.F (p i - p j + t • -u i) -
        G.sqr.F (p i - p j + t • u j) + G.sqr.F (p i - p j)) / t ^ 2 := fun t => by
    have a := G.plancherel hr.integrable (ι := ι ⊕ ι) (Sum.elim (fun _ => t⁻¹) fun _ => -t⁻¹)
      (Sum.elim (fun i => p i - t • u i) p)
    have e : ∀ x, ∑ j, Sum.elim (fun _ => t⁻¹) (fun _ => -t⁻¹) j *
        G.F (x - Sum.elim (fun i => p i - t • u i) p j) = f t x := fun x => by
      rw [Fintype.sum_sum_type, hf]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [e] at a
    refine ⟨a.1, a.2.trans ?_⟩
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show p i - p j + t • (-u i + u j) = p i - t • u i - (p j - t • u j) by module,
      show p i - p j + t • -u i = p i - t • u i - p j by module,
      show p i - p j + t • u j = p i - (p j - t • u j) by module]
    ring
  set U := ∑ i, ‖u i‖ with hU
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hUi : ∀ i, ‖u i‖ ≤ U := fun i =>
    Finset.single_le_sum (f := fun i => ‖u i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
  set t₀ := 1 / (1 + U) with ht₀
  have ht₀0 : 0 < t₀ := by positivity
  have ht₀1 : t₀ ≤ 1 := by rw [ht₀, div_le_one (by positivity)]; linarith
  have h1 : ∀ t, 0 < t → t ≤ t₀ → ∀ x, |f t x - D x| ≤ t * W x := fun t ht ht1 x => by
    have e : f t x - D x = ∑ i, (G.F (x - p i + t • u i) - G.F (x - p i) - G.dF (x - p i) (t • u i)) / t := by
      simp only [hf, hD]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [G.dF_smul, show x - (p i - t • u i) = x - p i + t • u i by abel]
      field_simp
    rw [e, hW]
    dsimp only
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h2 : ‖t • u i‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      rw [ht₀, le_div_iff₀ (by positivity)] at ht1
      nlinarith [hUi i, norm_nonneg (u i)]
    have h3 := (h (x - p i)).2.2 (t • u i) h2
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
    refine h3.trans ?_
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    have h4 : 0 ≤ C * dcy (3 : ℕ) (x - p i) := mul_nonneg hC (dcy_pos _ _).le
    have h5 : 0 ≤ C * dcy (3 : ℕ) (x - p i) * ‖u i‖ * t ^ 2 := by positivity
    nlinarith
  have h2 : ∀ t, 0 < t → t ≤ t₀ → |(∫ x, D x ^ 2) - ∫ x, f t x ^ 2| ≤ (3 * ∫ x, W x ^ 2) * t :=
    fun t ht ht1 => by
    rw [← integral_sub hDi (hfi t).1, ← Real.norm_eq_abs, mul_right_comm, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hW2.const_mul _) (Eventually.of_forall fun x => ?_)
    have a1 := h1 t ht ht1 x
    have a2 := hDW x
    have a3 := hW0 x
    have e : D x ^ 2 - f t x ^ 2 = -(f t x - D x) * (2 * D x + (f t x - D x)) := by ring
    rw [Real.norm_eq_abs, e, abs_mul, abs_neg]
    have a4 : |2 * D x + (f t x - D x)| ≤ 3 * W x := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : t * W x ≤ W x := mul_le_of_le_one_left a3 (ht1.trans ht₀1)
      linarith
    calc _ ≤ t * W x * (3 * W x) := mul_le_mul a1 a4 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨C3, hC3, hT⟩ := G.sqr.taylor
  have h3 : ∃ B : ℝ, ∀ t, 0 < t → |(∫ x, f t x ^ 2) - R| ≤ B * t := by
    refine ⟨∑ i, ∑ j, C3 * (‖-u i + u j‖ ^ 3 + ‖-u i‖ ^ 3 + ‖u j‖ ^ 3), fun t ht => ?_⟩
    rw [(hfi t).2, hR, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    set z := p i - p j
    have b1 := hT z (t • (-u i + u j))
    have b2 := hT z (t • -u i)
    have b3 := hT z (t • u j)
    have b4 := bf_polar (G.sqr.ddF_symm z) (-u i) (u j)
    have b5 : bf (G.sqr.ddF z) (-u i) (u j) = -bf (G.sqr.ddF z) (u i) (u j) := by
      simp only [bf_eq, PiLp.neg_apply]; ring
    have b6 : G.sqr.dF z (-u i + u j) = G.sqr.dF z (-u i) + G.sqr.dF z (u j) := by
      unfold dF
      rw [← neg_add, ← integral_add (G.sqr.integrable_d _ _) (G.sqr.integrable_d _ _)]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [inner_add_left]; ring
    rw [G.sqr.dF_smul, bf_smul, norm_smul, Real.norm_of_nonneg ht.le] at b1 b2 b3
    rw [b6] at b1
    rw [b5] at b4
    set X1 := G.sqr.F (z + t • (-u i + u j)) - G.sqr.F z - t * (G.sqr.dF z (-u i) + G.sqr.dF z (u j)) -
      t ^ 2 * bf (G.sqr.ddF z) (-u i + u j) (-u i + u j) / 2 with hX1
    set X2 := G.sqr.F (z + t • -u i) - G.sqr.F z - t * G.sqr.dF z (-u i) -
      t ^ 2 * bf (G.sqr.ddF z) (-u i) (-u i) / 2 with hX2
    set X3 := G.sqr.F (z + t • u j) - G.sqr.F z - t * G.sqr.dF z (u j) -
      t ^ 2 * bf (G.sqr.ddF z) (u j) (u j) / 2 with hX3
    have e : (G.sqr.F (z + t • (-u i + u j)) - G.sqr.F (z + t • -u i) - G.sqr.F (z + t • u j) +
        G.sqr.F z) / t ^ 2 - -bf (G.sqr.ddF z) (u i) (u j) = (X1 - X2 - X3) / t ^ 2 := by
      have b7 : -bf (G.sqr.ddF z) (u i) (u j) = (bf (G.sqr.ddF z) (-u i + u j) (-u i + u j) -
        bf (G.sqr.ddF z) (-u i) (-u i) - bf (G.sqr.ddF z) (u j) (u j)) / 2 := by linarith
      rw [b7, hX1, hX2, hX3]; field_simp; ring
    rw [e, abs_div, abs_of_pos (by positivity : 0 < t ^ 2), div_le_iff₀ (by positivity)]
    calc |X1 - X2 - X3| ≤ |X1| + |X2| + |X3| := (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
      _ ≤ C3 * (t * ‖-u i + u j‖) ^ 3 + C3 * (t * ‖-u i‖) ^ 3 + C3 * (t * ‖u j‖) ^ 3 := by gcongr
      _ = _ := by ring
  obtain ⟨B, hB⟩ := h3
  have h4 : |(∫ x, D x ^ 2) - R| ≤ 0 := by
    refine le_zero_of_small (C := 3 * (∫ x, W x ^ 2) + B) ht₀0 fun t ht ht1 => ?_
    have a1 := h2 t ht ht1
    have a2 := hB t ht
    have : (∫ x, D x ^ 2) - R = ((∫ x, D x ^ 2) - ∫ x, f t x ^ 2) + ((∫ x, f t x ^ 2) - R) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    linarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h4)

end LJ.Low
