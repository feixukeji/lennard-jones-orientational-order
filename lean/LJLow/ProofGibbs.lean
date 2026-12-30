import LJLow.GibbsC
import LJLow.ProofPress

/-!
# Corollary 1.5: the density of Gibbs states

The density of a translation invariant tempered Gibbs state at `(β, μ)` is a subgradient of the pressure at `μ`.  The paper derives this
from the variational principle.  Here it follows from the DLR equations in a large square: `e^{β(μ' - μ) N - β A + c}` has expectation at
most `1`, where `A` is the attraction across the boundary and `c = log Ξ(μ) - log Ξ(μ')` up to boundary terms.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace LJ.Low.GB

open LJ LJ.Local LJ.LowStatement

variable {m n β μ : ℝ} {P : Measure Config}

theorem dlr_le (hP : GibbsState m n β μ P) {z : Plane} {s : ℝ} (hs : 0 < s) {f : Config → ℝ≥0∞}
    (hf : Measurable f) {K : ℝ≥0∞} (hK0 : K ≠ 0) (hKt : K ≠ ⊤) {F : ∀ N : ℕ, (Fin N → Plane) → ℝ≥0∞} (hF : poissonInt (Local.square z s) F ≤ K)
    (h : ∀ S : Config, ∀ N, ∀ᵐ x : Fin N → Plane, (∀ i, x i ∈ Local.square z s) →
        K * (LowStatement.boltz m n β μ (S.out (Local.square z s)) x * f ((S.out (Local.square z s)).add x)) ≤
          partOut m n β μ (Local.square z s) (S.out (Local.square z s)) * F N x) :
    ∫⁻ S, f S ∂P ≤ 1 := by
  have := hP.prob
  rw [hP.dlr z s hs f hf]
  have key : ∀ S : Config, (partOut m n β μ (Local.square z s) (S.out (Local.square z s)))⁻¹ *
      poissonInt (Local.square z s) (fun _ x => LowStatement.boltz m n β μ (S.out (Local.square z s)) x * f ((S.out (Local.square z s)).add x)) ≤ 1 := by
    intro S
    set Z := partOut m n β μ (Local.square z s) (S.out (Local.square z s)) with hZ
    set J := poissonInt (Local.square z s) (fun _ x => LowStatement.boltz m n β μ (S.out (Local.square z s)) x * f ((S.out (Local.square z s)).add x)) with hJ
    by_cases hZt : Z = ⊤
    · rw [hZt, ENNReal.inv_top, zero_mul]; exact zero_le
    have h1 : K * J ≤ Z * K := by
      rw [hJ, ← poissonInt_const_mul hKt]
      refine (poissonInt_mono_ae (measurableSet_square z s) (h S)).trans ?_
      rw [poissonInt_const_mul hZt]
      exact mul_le_mul_right hF _
    have h2 : J ≤ Z := by
      rw [mul_comm Z] at h1
      exact (ENNReal.mul_le_mul_iff_right hK0 hKt).mp h1
    calc Z⁻¹ * J ≤ Z⁻¹ * Z := mul_le_mul_right h2 _
      _ ≤ 1 := ENNReal.inv_mul_le_one Z
  refine (lintegral_mono key).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-! ### Partition functions -/

lemma poissonInt_free (hn : 2 < n) (hm : n < m) (β μ : ℝ) {Λ : Set Plane} (hΛ : MeasurableSet Λ) :
    poissonInt Λ (fun N x => ENNReal.ofReal (Real.exp (-β * (Gen.energy m n x - μ * N)))) =
      ENNReal.ofReal (Real.exp (-(volume Λ).toReal)) * cI Λ (gW m n β μ) := by
  unfold poissonInt cI cT
  congr 1
  refine tsum_congr fun k => ?_
  congr 1
  have e : (univ.pi fun _ : Fin k => Λ) = {x : Fin k → Plane | ∀ i, x i ∈ Λ} := by ext x; simp
  rw [e]
  refine setLIntegral_congr_fun_ae (measurableSet_pi hΛ) ?_
  filter_upwards [Local.ae_injective k] with x hxi _
  unfold gW
  rw [EF_im hn hm hxi, card_im hxi, Fintype.card_fin]
  congr 2; ring

lemma cI_eq_lX (hn : 2 < n) (hm : n < m) (hβ : 0 < β) (μ L : ℝ) : cI (squareBox L) (gW m n β μ) = ENNReal.ofReal (Real.exp (lX m n β μ L)) := by
  unfold lX
  rw [Real.exp_log (lt_of_lt_of_le one_pos (one_le_sqX hn hm hβ μ L)), ENNReal.ofReal_toReal (sqX_ne_top hn hm hβ μ L)]

lemma poissonInt_upper (hn : 2 < n) (hm : n < m) (hβ : 0 < β) (μ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    poissonInt (Local.square 0 L) (fun N x => ENNReal.ofReal (Real.exp (-β * (Gen.energy m n x - μ * N)))) ≤
      ENNReal.ofReal (Real.exp (lX m n β μ L - L ^ 2)) := by
  rw [poissonInt_free hn hm β μ (measurableSet_square 0 L), volume_square 0 hL, ENNReal.toReal_ofReal (by positivity), sub_eq_neg_add, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le, ← cI_eq_lX hn hm hβ]
  have hsub : Local.square 0 L ⊆ squareBox L := fun x hx i => by
    have h := hx i
    have e : (0 : Plane) i = 0 := rfl
    rw [e, zero_add] at h
    exact ⟨h.1, h.2.le⟩
  exact mul_le_mul_right (cI_mono_set hsub _) _

lemma gW_shift (m n β μ : ℝ) (t : Plane) {κ : Type} [Fintype κ] (x : κ → Plane) : gW m n β μ (im fun i => x i + t) = gW m n β μ (im x) := by
  unfold gW
  have h2 : (im fun i => x i + t) = (im x).image (· + t) := by unfold im; rw [Finset.image_image]; rfl
  have hinj : Function.Injective (· + t) := add_left_injective _
  rw [h2, Finset.card_image_of_injective _ hinj]
  unfold EF
  rw [Finset.sum_image fun a _ b _ h => hinj h]
  simp_rw [Finset.sum_image fun a _ b _ h => hinj h, add_sub_add_right_eq_sub]

lemma outerV_nonpos (hn : 2 < n) (hm : n < m) {L : ℝ} {N : ℕ} {x : Fin N → Plane} (hx : ∀ i, x i ∈ innerSq 0 L 1) (S : Config) :
    outerV m n x (S.out (Local.square 0 L)) ≤ 0 := by
  unfold outerV
  refine Finset.sum_nonpos fun i _ => tsum_nonpos fun y => V_nonpos hn hm ?_
  rw [dist_eq_norm]
  exact le_norm_of_inner (hx i) y.2.2

/-- The points outside lower the energy of the points in the smaller square. -/
lemma partOut_lower (hn : 2 < n) (hm : n < m) (hβ : 0 < β) (μ : ℝ) {L : ℝ} (hL : 0 ≤ L) (S : Config) :
    ENNReal.ofReal (Real.exp (lX m n β μ (L - 3) - L ^ 2)) ≤ partOut m n β μ (Local.square 0 L) (S.out (Local.square 0 L)) := by
  have hI := measurableSet_innerSq 0 L 1
  have h1 : cI (squareBox (L - 3)) (gW m n β μ) ≤ cI (innerSq 0 L 1) (gW m n β μ) := by
    rw [← cI_translate (innerSq 0 L 1) (dg 1) fun κ _ x => gW_shift m n β μ (dg 1) x]
    refine cI_mono_set (fun x hx => ?_) _
    rw [mem_preimage, mem_innerSq]
    intro i
    have h := hx i
    have e : (0 : Plane) i = 0 := rfl
    rw [PiLp.add_apply, dg_apply, e]
    constructor <;> linarith [h.1, h.2]
  rw [sub_eq_neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, ← cI_eq_lX hn hm hβ]
  unfold partOut
  have h2 : ENNReal.ofReal (Real.exp (-L ^ 2)) * cI (innerSq 0 L 1) (gW m n β μ) ≤
      poissonInt (Local.square 0 L) (fun _ x => LowStatement.boltz m n β μ (S.out (Local.square 0 L)) x) := by
    unfold poissonInt cI cT
    rw [volume_square 0 hL, ENNReal.toReal_ofReal (by positivity)]
    refine mul_le_mul_right (ENNReal.tsum_le_tsum fun k => mul_le_mul_right ?_ _) _
    have e : (univ.pi fun _ : Fin k => innerSq 0 L 1) = {x : Fin k → Plane | ∀ i, x i ∈ innerSq 0 L 1} := by ext x; simp
    rw [← e]
    refine le_trans ?_ (lintegral_mono_set (pi_mono fun _ _ => innerSq_subset zero_le_one))
    refine lintegral_mono_ae ?_
    rw [ae_restrict_iff' (MeasurableSet.univ_pi fun _ => hI)]
    filter_upwards [Local.ae_injective k] with x hxi hx
    have h3 := outerV_nonpos hn hm (fun i => hx i (mem_univ i)) S
    unfold gW LowStatement.boltz
    rw [EF_im hn hm hxi, card_im hxi, Fintype.card_fin]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have h4 : 0 ≤ β * -outerV m n x (S.out (Local.square 0 L)) := mul_nonneg hβ.le (by linarith)
    linarith
  exact (mul_le_mul_right h1 _).trans h2

/-! ### The inequality in a square -/

lemma meas_square_ne_top (S : Config) (L : ℝ) : S.meas (Local.square 0 L) ≠ ⊤ := by
  refine (Config.meas_lt_top_of_bdd (S := S) (r := 2 * L) fun x hx => ?_).ne
  have := mem_square_norm hx
  rwa [sub_zero, ← mem_closedBall_zero_iff] at this

/-- `log Ξ(μ) + β (μ' - μ) ρ L² ≤ log Ξ(μ') + β E A` up to a shift of `L`. -/
theorem square_ineq (hn : 2 < n) (hm : n < m) (hG : GibbsState m n β μ P) (hP : Stationary P) (hβ : 0 < β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ μ' L : ℝ, 0 < L →
      lX m n β μ (L - 3) + β * (μ' - μ) * ((density P).toReal * L ^ 2) ≤ lX m n β μ' L + K * (wL n L * L ^ 2 + 4 * (L * √L)) := by
  have := hP.prob
  obtain ⟨D, hD0, hD⟩ := V_ge hn hm
  obtain ⟨K, hK, hA⟩ := attr_small hn hm hG hP hβ hD0
  have hρ := density_ne_top hn hm hG hP hβ
  refine ⟨β * K, by positivity, fun μ' L hL => ?_⟩
  have hΛ := measurableSet_square 0 L
  obtain ⟨t, ht⟩ : ∃ t, t = β * (μ' - μ) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = lX m n β μ (L - 3) - lX m n β μ' L := ⟨_, rfl⟩
  set a : Config → ℝ≥0∞ := fun S => ENNReal.ofReal t * S.meas (Local.square 0 L) with ha
  set b : Config → ℝ≥0∞ := fun S => ENNReal.ofReal β * attr D n L S + ENNReal.ofReal (-t) * S.meas (Local.square 0 L) with hb
  have ham : Measurable a := (measurable_cnt 0 L).const_mul _
  have hbm : Measurable b := ((measurable_attr D n L).const_mul _).add ((measurable_cnt 0 L).const_mul _)
  have hat : ∀ S, a S ≠ ⊤ := fun S => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (meas_square_ne_top S L)
  set f : Config → ℝ≥0∞ := fun S => if b S = ⊤ then 0 else ENNReal.ofReal (Real.exp ((a S).toReal - (b S).toReal + c)) with hf
  have hfm : Measurable f := Measurable.ite (hbm (measurableSet_singleton ⊤)) measurable_const
    (Real.measurable_exp.comp ((ham.ennreal_toReal.sub hbm.ennreal_toReal).add_const c)).ennreal_ofReal
  have hβ0 : ENNReal.ofReal β ≠ 0 := (ENNReal.ofReal_pos.mpr hβ).ne'
  have h1 : ∫⁻ S, f S ∂P ≤ 1 := by
    refine dlr_le hG hL hfm (K := ENNReal.ofReal (Real.exp (lX m n β μ' L - L ^ 2))) (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top
      (poissonInt_upper hn hm hβ μ' hL.le) fun S N => ?_
    filter_upwards [Local.ae_injective N] with x hxi hx
    set ξ := S.out (Local.square 0 L) with hξ
    have hN : (ξ.add x).meas (Local.square 0 L) = N := S.meas_add hΛ hxi hx
    have hbx : b (ξ.add x) = ENNReal.ofReal β * ∑ i, nbr D n ξ (x i) + ENNReal.ofReal (-t) * N := by
      simp only [hb]; rw [hN, hξ, attr_add D n S hxi hx]
    have hax : a (ξ.add x) = ENNReal.ofReal t * N := by simp only [ha]; rw [hN]
    by_cases hbt : b (ξ.add x) = ⊤
    · simp only [hf]; rw [ite_eq_left hbt, mul_zero, mul_zero]; exact zero_le
    have hs : ∑ i, nbr D n ξ (x i) ≠ ⊤ := by
      intro h'
      rw [hbx, h', ENNReal.mul_top hβ0, top_add] at hbt
      exact hbt rfl
    have ho := outer_ge hD hD0 hs
    have hbr : (b (ξ.add x)).toReal = β * (∑ i, nbr D n ξ (x i)).toReal + max (-t) 0 * N := by
      rw [hbx, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ.le,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal', ENNReal.toReal_natCast]
    have har : (a (ξ.add x)).toReal = max t 0 * N := by
      rw [hax, ENNReal.toReal_mul, ENNReal.toReal_ofReal', ENNReal.toReal_natCast]
    obtain ⟨w, hw⟩ : ∃ w, w = (∑ i, nbr D n ξ (x i)).toReal := ⟨_, rfl⟩
    rw [← hw] at ho hbr
    simp only [hf]
    rw [ite_eq_right hbt, hbr, har]
    refine le_trans ?_ (mul_le_mul_left (partOut_lower hn hm hβ μ hL.le S) _)
    unfold LowStatement.boltz
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have h3 : 0 ≤ β * (outerV m n x ξ + w) := mul_nonneg hβ.le (by linarith)
    have h4 : max t 0 - max (-t) 0 = t := by
      rcases le_total 0 t with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have h5 : max t 0 * (N : ℝ) - max (-t) 0 * N = β * (μ' - μ) * N := by rw [← sub_mul, h4, ht]
    rw [hc]
    linarith
  have h2 := mean_le ham hbm hat h1
  have hNm : ∫⁻ S, S.meas (Local.square 0 L) ∂P = ENNReal.ofReal ((density P).toReal * L ^ 2) := by
    rw [intensity_eq hP hρ hΛ, volume_square 0 hL.le, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hρ]
  have hR0 : 0 ≤ (density P).toReal * L ^ 2 := by positivity
  have h3 : ∫⁻ S, a S ∂P = ENNReal.ofReal t * ENNReal.ofReal ((density P).toReal * L ^ 2) := by
    simp only [ha]; rw [lintegral_const_mul _ (measurable_cnt 0 L), hNm]
  have h4 : ∫⁻ S, b S ∂P ≤ ENNReal.ofReal β * ENNReal.ofReal (K * (wL n L * L ^ 2 + 4 * (L * √L))) +
      ENNReal.ofReal (-t) * ENNReal.ofReal ((density P).toReal * L ^ 2) := by
    simp only [hb]
    rw [lintegral_add_left ((measurable_attr D n L).const_mul _), lintegral_const_mul _ (measurable_attr D n L),
      lintegral_const_mul _ (measurable_cnt 0 L), hNm]
    exact add_le_add_left (mul_le_mul_right (hA L hL.le) _) _
  have hw := wL_pos n L
  obtain ⟨A, hAd⟩ : ∃ A, A = K * (wL n L * L ^ 2 + 4 * (L * √L)) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hAd]; positivity
  obtain ⟨R, hR⟩ : ∃ R, R = (density P).toReal * L ^ 2 := ⟨_, rfl⟩
  rw [← hR] at hR0
  rw [h3, ← hR] at h2
  rw [← hAd, ← hR] at h4
  have h5 := h2.trans (add_le_add_left h4 _)
  have h6 := ENNReal.toReal_mono (by finiteness) h5
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)] at h6
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal', max_eq_left hR0, max_eq_left hA0, max_eq_left hβ.le] at h6
  have hmx : ∀ u : ℝ, max u 0 - max (-u) 0 = u := fun u => by
    rcases le_total 0 u with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have h7 : max t 0 * R - max (-t) 0 * R = t * R := by rw [← sub_mul, hmx]
  have h8 := hmx c
  have h9 : lX m n β μ (L - 3) - lX m n β μ' L = c := hc.symm
  rw [← ht, ← hR, mul_assoc β K, ← hAd]
  linarith

/-! ### The thermodynamic limit -/

lemma lX_rate (hn : 2 < n) (hm : n < m) (hβ : 0 < β) (μ : ℝ) : Tendsto (fun L : ℝ => lX m n β μ L / (β * L ^ 2)) atTop (𝓝 (pressure m n β μ)) := by
  refine (pressure_tendsto hn hm hβ μ).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [lX_eq hn hm hβ μ hL]

/-- The density is a subgradient of the pressure. -/
theorem density_subgradient (hn : 2 < n) (hm : n < m) (hG : GibbsState m n β μ P) (hP : Stationary P) (hβ : 0 < β) (μ' : ℝ) :
    pressure m n β μ + (μ' - μ) * (density P).toReal ≤ pressure m n β μ' := by
  obtain ⟨K, hK, h⟩ := square_ineq hn hm hG hP hβ
  have h1 : Tendsto (fun L : ℝ => lX m n β μ (L - 3) / (β * (L - 3) ^ 2) * ((L - 3) / L) ^ 2) atTop (𝓝 (pressure m n β μ * 1 ^ 2)) := by
    refine Tendsto.mul ((lX_rate hn hm hβ μ).comp (tendsto_atTop_add_const_right _ (-3) tendsto_id)) (Tendsto.pow ?_ 2)
    have h2 : Tendsto (fun L : ℝ => 1 - 3 * L⁻¹) atTop (𝓝 (1 - 3 * 0)) := tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul 3)
    rw [mul_zero, sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    field_simp
  rw [one_pow, mul_one] at h1
  have h2 := (lX_rate hn hm hβ μ').add ((attr_rate hn).const_mul (K / β))
  rw [mul_zero, add_zero] at h2
  have h3 := h1.add_const ((μ' - μ) * (density P).toReal)
  refine le_of_tendsto_of_tendsto h3 h2 ?_
  filter_upwards [eventually_gt_atTop 3] with L hL
  have hL0 : 0 < L := by linarith
  have hL3 : L - 3 ≠ 0 := by linarith
  have h4 := h μ' L hL0
  have h5 : 0 < β * L ^ 2 := by positivity
  have h6 := div_le_div_of_nonneg_right h4 h5.le
  have e1 : lX m n β μ (L - 3) / (β * (L - 3) ^ 2) * ((L - 3) / L) ^ 2 + (μ' - μ) * (density P).toReal =
      (lX m n β μ (L - 3) + β * (μ' - μ) * ((density P).toReal * L ^ 2)) / (β * L ^ 2) := by field_simp
  have e2 : lX m n β μ' L / (β * L ^ 2) + K / β * ((wL n L * L ^ 2 + 4 * (L * √L)) / L ^ 2) =
      (lX m n β μ' L + K * (wL n L * L ^ 2 + 4 * (L * √L))) / (β * L ^ 2) := by field_simp
  rw [e1, e2]; exact h6

end LJ.Low.GB

namespace LJ.Low

open LJ LJ.Local LJ.LowStatement GB

/-- **Corollary 1.5**. -/
theorem gibbsDensity : GibbsDensity := fun m n η ε hn hm hη hε => by
  obtain ⟨β₀, hβ₀, h⟩ := pressureSlopes m n 1 η ε hn hm one_pos hη hε
  refine ⟨β₀, hβ₀, fun β hβ μ P hG hP => ?_⟩
  have hβ0 : 0 < β := lt_of_lt_of_le hβ₀ hβ
  obtain ⟨hd, h1, h2, -⟩ := h β hβ
  have hρ := density_ne_top hn hm hG hP hβ0
  have hsub := density_subgradient hn hm hG hP hβ0
  have hr : (density P).toReal ≤ derivWithin (pressure m n β) (Ioi μ) μ := by
    have h3 := (hd μ).1.hasDerivWithinAt
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h3
    refine ge_of_tendsto h3 ?_
    filter_upwards [self_mem_nhdsWithin] with μ' hμ'
    have h4 : 0 < μ' - μ := sub_pos.mpr hμ'
    rw [slope_def_field, le_div_iff₀ h4]
    linarith [hsub μ']
  have hl : derivWithin (pressure m n β) (Iio μ) μ ≤ (density P).toReal := by
    have h3 := (hd μ).2.hasDerivWithinAt
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h3
    refine le_of_tendsto h3 ?_
    filter_upwards [self_mem_nhdsWithin] with μ' hμ'
    have h4 : μ' - μ < 0 := sub_neg.mpr hμ'
    rw [slope_def_field, div_le_iff_of_neg h4]
    linarith [hsub μ']
  refine ⟨fun hμ => ?_, fun hμ => ?_⟩
  · rw [← ENNReal.ofReal_toReal hρ]
    exact ENNReal.ofReal_le_ofReal (hr.trans (h1 μ hμ))
  · rw [← ENNReal.ofReal_toReal hρ]
    exact ENNReal.ofReal_le_ofReal ((h2 μ hμ).trans hl)

end LJ.Low