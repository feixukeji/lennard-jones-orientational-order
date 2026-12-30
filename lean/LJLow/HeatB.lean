import LJLow.VarC
import LJLow.StatementHeat
import LJLow.ProofFrozen

/-!
# The specific heat as a derivative, and its averages over intervals of temperatures

`heat_avg`, `heat_mean`, `heat_measure`: the averages of the specific heat follow from equipartition and from the
lower bound, for every family of ensembles.
-/

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

namespace LJ.Low

open LJ LowStatement

lemma evar_eq (β : ℝ) (Λ : Set Plane) {N : ℕ} (U : (Fin N → Plane) → ℝ) : variance β Λ U = evar β Λ U := rfl

/-- The moments of the energy. -/
noncomputable def mom (k : ℕ) (Λ : Set Plane) {N : ℕ} (U : (Fin N → Plane) → ℝ) (β : ℝ) : ℝ :=
  ∫ x in confs Λ N, U x ^ k * Real.exp (-β * U x)

namespace Ens
variable {Λ : Set Plane} {N : ℕ} {U : (Fin N → Plane) → ℝ} {c : ℝ} (E : Ens Λ U c)
include E

lemma int_mom {β : ℝ} (hβ : 0 < β) (k : ℕ) : IntegrableOn (fun x => U x ^ k * Real.exp (-β * U x)) (confs Λ N) := by
  have h := (E.shift 0).integrable_pow hβ k
  simpa only [sub_zero] using h

lemma mom_zero (β : ℝ) : mom 0 Λ U β = ∫ x in confs Λ N, Real.exp (-β * U x) := by simp [mom]

lemma mom_pos {β : ℝ} (hβ : 0 < β) : 0 < mom 0 Λ U β := by rw [E.mom_zero]; exact E.integral_pos hβ.le

lemma hasDerivAt_mom {β : ℝ} (hβ : 0 < β) (k : ℕ) : HasDerivAt (mom k Λ U) (-mom (k + 1) Λ U β) β := by
  have hs : Ioo (β / 2) (3 / 2 * β) ∈ 𝓝 β := Ioo_mem_nhds (by linarith) (by linarith)
  have j1 := (E.int_mom (show 0 < β / 2 by positivity) (k + 1)).norm
  have j2 := (E.int_mom (show 0 < 3 / 2 * β by positivity) (k + 1)).norm
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (confs Λ N)) hs
    (F := fun b x => U x ^ k * Real.exp (-b * U x)) (F' := fun b x => -(U x ^ (k + 1) * Real.exp (-b * U x)))
    (bound := fun x => ‖U x ^ (k + 1) * Real.exp (-(β / 2) * U x)‖ + ‖U x ^ (k + 1) * Real.exp (-(3 / 2 * β) * U x)‖)
    (Eventually.of_forall fun b => ((E.mU.pow_const k).mul (E.mU.const_mul _).exp).aestronglyMeasurable)
    (E.int_mom hβ k) (((E.mU.pow_const (k + 1)).mul (E.mU.const_mul _).exp).neg.aestronglyMeasurable)
    (Eventually.of_forall fun x b hb => ?_) (j1.fun_add j2) (Eventually.of_forall fun x b _ => ?_)
  · have h1 := h.2
    simp only [integral_neg] at h1
    exact h1
  · rw [norm_neg, norm_mul, norm_mul, norm_mul, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    rcases le_total 0 (U x) with h | h
    · have : Real.exp (-b * U x) ≤ Real.exp (-(β / 2) * U x) := Real.exp_le_exp.mpr (by nlinarith [hb.1])
      linarith [Real.exp_pos (-(3 / 2 * β) * U x)]
    · have : Real.exp (-b * U x) ≤ Real.exp (-(3 / 2 * β) * U x) := Real.exp_le_exp.mpr (by nlinarith [hb.2])
      linarith [Real.exp_pos (-(β / 2) * U x)]
  · have h1 : HasDerivAt (fun b : ℝ => Real.exp (-b * U x)) (Real.exp (-b * U x) * (-1 * U x)) b :=
      (((hasDerivAt_id b).neg).mul_const (U x)).exp
    have h2 := h1.const_mul (U x ^ k)
    refine h2.congr_deriv ?_
    ring

lemma mean_mom (β : ℝ) : mean β Λ U U = mom 1 Λ U β / mom 0 Λ U β := by
  rw [E.mom_zero]; simp [mean, mom]

lemma evar_mom {β : ℝ} (hβ : 0 < β) : evar β Λ U = mom 2 Λ U β / mom 0 Λ U β - (mom 1 Λ U β / mom 0 Λ U β) ^ 2 := by
  have Z := E.mom_pos hβ
  obtain ⟨e, he⟩ : ∃ e, e = mean β Λ U U := ⟨_, rfl⟩
  have he' := he
  rw [E.mean_mom] at he'
  unfold evar
  rw [← he, mean, ← E.mom_zero]
  have h1 : ∫ x in confs Λ N, (U x - e) ^ 2 * Real.exp (-β * U x) = mom 2 Λ U β - 2 * e * mom 1 Λ U β + e ^ 2 * mom 0 Λ U β := by
    have e1 : (fun x => (U x - e) ^ 2 * Real.exp (-β * U x)) = fun x => (U x ^ 2 * Real.exp (-β * U x) -
        2 * e * (U x ^ 1 * Real.exp (-β * U x))) + e ^ 2 * (U x ^ 0 * Real.exp (-β * U x)) := by funext x; ring
    rw [e1, integral_add ((E.int_mom hβ 2).sub' ((E.int_mom hβ 1).const_mul _)) ((E.int_mom hβ 0).const_mul _),
      integral_sub (E.int_mom hβ 2) ((E.int_mom hβ 1).const_mul _), integral_const_mul, integral_const_mul]
    rfl
  rw [h1, ← he']
  have h2 : mom 1 Λ U β = e * mom 0 Λ U β := by rw [he', div_mul_cancel₀ _ Z.ne']
  rw [h2]; field_simp; ring

lemma evar_nonneg {β : ℝ} (hβ : 0 < β) : 0 ≤ evar β Λ U := by
  unfold evar mean
  exact div_nonneg (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (E.integral_pos hβ.le).le

/-- The derivative of the mean energy. -/
lemma hasDerivAt_mean {β : ℝ} (hβ : 0 < β) : HasDerivAt (fun b => mean b Λ U U) (-evar β Λ U) β := by
  have Z := E.mom_pos hβ
  have h := (E.hasDerivAt_mom hβ 1).fun_div (E.hasDerivAt_mom hβ 0) Z.ne'
  have e : (fun b => mean b Λ U U) = fun b => mom 1 Λ U b / mom 0 Λ U b := by funext b; exact E.mean_mom b
  rw [e, E.evar_mom hβ]
  refine h.congr_deriv ?_
  field_simp; ring

lemma continuousAt_evar {β : ℝ} (hβ : 0 < β) : ContinuousAt (fun b => evar b Λ U) β := by
  have Z := E.mom_pos hβ
  have h : ContinuousAt (fun b => mom 2 Λ U b / mom 0 Λ U b - (mom 1 Λ U b / mom 0 Λ U b) ^ 2) β :=
    (((E.hasDerivAt_mom hβ 2).continuousAt).div (E.hasDerivAt_mom hβ 0).continuousAt Z.ne').sub
      ((((E.hasDerivAt_mom hβ 1).continuousAt).div (E.hasDerivAt_mom hβ 0).continuousAt Z.ne').pow 2)
  refine h.congr ?_
  filter_upwards [lt_mem_nhds hβ] with b hb
  exact (E.evar_mom hb).symm

lemma hasDerivAt_heat {T : ℝ} (hT : 0 < T) : HasDerivAt (fun T => mean (1 / T) Λ U U / N) (specHeat T Λ U) T := by
  have h1 : HasDerivAt (fun T : ℝ => 1 / T) (-(1 / T) ^ 2) T := by
    have := hasDerivAt_inv hT.ne'
    simp only [one_div]
    refine this.congr_deriv ?_
    rw [inv_pow]
  have h2 : HasDerivAt (fun b => mean b Λ U U) (-evar (1 / T) Λ U) (1 / T) := E.hasDerivAt_mean (by positivity)
  have h3 := (h2.comp T h1).div_const (N : ℝ)
  refine h3.congr_deriv ?_
  unfold specHeat
  rw [evar_eq]; ring

lemma continuousOn_heat : ContinuousOn (fun T => specHeat T Λ U) (Ioi 0) := fun T hT => by
  have hT' : 0 < T := hT
  have h1 : ContinuousAt (fun T : ℝ => 1 / T) T := continuousAt_const.div continuousAt_id hT'.ne'
  have h2 : ContinuousAt (fun T : ℝ => evar (1 / T) Λ U) T := (E.continuousAt_evar (show 0 < 1 / T by positivity)).comp (f := fun T : ℝ => 1 / T) h1
  exact (((h1.pow 2).mul h2).div_const _).continuousWithinAt

lemma specHeat_nonneg {T : ℝ} (hT : 0 < T) : 0 ≤ specHeat T Λ U := by
  unfold specHeat
  rw [evar_eq]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (E.evar_nonneg (by positivity))) (Nat.cast_nonneg _)

lemma heat_int {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : ContinuousOn (fun T => specHeat T Λ U) (uIcc a b) := by
  rw [uIcc_of_le hab]
  exact E.continuousOn_heat.mono fun t ht => ha.trans_le ht.1

lemma integral_heat {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, specHeat t Λ U = mean (1 / b) Λ U U / N - mean (1 / a) Λ U U / N := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun T => mean (1 / T) Λ U U / N) (fun t ht => ?_)
    (E.heat_int ha hab).intervalIntegrable
  rw [uIcc_of_le hab] at ht
  exact E.hasDerivAt_heat (ha.trans_le ht.1)

end Ens

section
variable {N : ℕ → ℕ} {Λ : ℕ → Set Plane} {U : ∀ k, (Fin (N k) → Plane) → ℝ} {c : ℕ → ℝ}

theorem heat_deriv (hE : ∀ᶠ k in atTop, Ens (Λ k) (U k) (c k)) : HeatDerivative Λ U := by
  filter_upwards [hE] with k E
  exact ⟨E.continuousOn_heat, fun T hT => E.hasDerivAt_heat hT⟩

variable (hN : ∀ᶠ k in atTop, 0 < N k) (hE : ∀ᶠ k in atTop, Ens (Λ k) (U k) (c k))
include hN hE

theorem heat_lower (hL : ∀ η : ℝ, 0 < η → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∀ᶠ k in atTop,
    (1 - η) * N k ≤ β ^ 2 * evar β (Λ k) (U k)) : HeatLower Λ U := fun ε hε => by
  obtain ⟨β₀, hβ₀, h⟩ := hL ε hε
  refine ⟨1 / β₀, by positivity, fun T hT hT0 => ?_⟩
  have h1 : β₀ ≤ 1 / T := by rw [le_div_iff₀ hT, mul_comm]; rwa [le_div_iff₀ hβ₀] at hT0
  filter_upwards [h _ h1, hN] with k hk hNk
  have hN' : (0 : ℝ) < N k := by exact_mod_cast hNk
  unfold specHeat
  rw [evar_eq, le_div_iff₀ hN']; exact hk

theorem heat_avg (hEq : IterLim fun β k => mean β (Λ k) (U k) (fun x => U k x - c k) / (N k * (1 / β)) - 1) : HeatAverage Λ U := by
  intro lam hlam ε hε
  have hl : 0 < lam - 1 := by linarith
  obtain ⟨β₀, h⟩ := hEq (ε * (lam - 1) / (lam + 1)) (by positivity)
  obtain ⟨β₁, hβ₁⟩ : ∃ β₁, β₁ = max β₀ 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ β₁ := by rw [hβ₁]; exact le_max_right _ _
  have hb0 : β₀ ≤ β₁ := by rw [hβ₁]; exact le_max_left _ _
  refine ⟨1 / (lam * β₁), by positivity, fun T hT hT0 => ?_⟩
  rw [le_div_iff₀ (by positivity)] at hT0
  have hlT : T ≤ lam * T := by nlinarith
  have h1 : β₁ ≤ 1 / (lam * T) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h2 : β₁ ≤ 1 / T := h1.trans (one_div_le_one_div_of_le hT hlT)
  filter_upwards [h _ (hb0.trans h1), h _ (hb0.trans h2), hN, hE] with k k1 k2 hNk E
  have hN' : (0 : ℝ) < N k := by exact_mod_cast hNk
  rw [E.integral_heat hT hlT]
  have e : ∀ t : ℝ, 0 < t → mean (1 / t) (Λ k) (U k) (U k) = mean (1 / t) (Λ k) (U k) (fun x => U k x - c k) + c k := fun t ht => by
    rw [E.mean_sub (show 0 < 1 / t by positivity)]; ring
  rw [e _ hT, e _ (by positivity : 0 < lam * T)]
  obtain ⟨p, hp⟩ : ∃ p, p = mean (1 / (lam * T)) (Λ k) (U k) (fun x => U k x - c k) / (N k * (1 / (1 / (lam * T)))) - 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = mean (1 / T) (Λ k) (U k) (fun x => U k x - c k) / (N k * (1 / (1 / T))) - 1 := ⟨_, rfl⟩
  rw [← hp] at k1
  rw [← hq] at k2
  have e1 : mean (1 / (lam * T)) (Λ k) (U k) (fun x => U k x - c k) = (p + 1) * (N k * (lam * T)) := by
    rw [hp, sub_add_cancel, one_div_one_div, div_mul_cancel₀ _ (by positivity)]
  have e2 : mean (1 / T) (Λ k) (U k) (fun x => U k x - c k) = (q + 1) * (N k * T) := by
    rw [hq, sub_add_cancel, one_div_one_div, div_mul_cancel₀ _ (by positivity)]
  rw [e1, e2]
  have e3 : 1 / ((lam - 1) * T) * (((p + 1) * (N k * (lam * T)) + c k) / N k - ((q + 1) * (N k * T) + c k) / N k) - 1 =
      (lam * p - q) / (lam - 1) := by field_simp; ring
  rw [e3, abs_div, abs_of_pos hl, div_le_iff₀ hl]
  have h3 : |lam * p - q| ≤ lam * |p| + |q| := by
    refine (abs_sub _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_pos (by linarith : 0 < lam)]
  have h4 : lam * |p| + |q| ≤ (lam + 1) * (ε * (lam - 1) / (lam + 1)) := by nlinarith
  refine (h3.trans h4).trans (le_of_eq ?_)
  field_simp

theorem heat_mean (hA : HeatAverage Λ U) (hL : HeatLower Λ U) : HeatMean Λ U := by
  intro lam hlam ε hε
  have hl : 0 < lam - 1 := by linarith
  obtain ⟨T₁, hT₁, h1⟩ := hA lam hlam (ε / 6) (by positivity)
  obtain ⟨T₂, hT₂, h2⟩ := hL (ε / 6) (by positivity)
  refine ⟨min T₁ (T₂ / lam), by positivity, fun T hT hT0 => ?_⟩
  have hT1 : T ≤ T₁ := hT0.trans (min_le_left _ _)
  have hT2 : lam * T ≤ T₂ := by
    have := hT0.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at this; linarith
  have hlT : T ≤ lam * T := by nlinarith
  have hlT0 : 0 < (lam - 1) * T := by positivity
  -- the part below `1 - ε/6` tends to zero
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ → ℝ, g = fun k t => max 0 (1 - ε / 6 - specHeat t (Λ k) (U k)) := ⟨_, rfl⟩
  have hgc : ∀ᶠ k in atTop, ContinuousOn (g k) (uIcc T (lam * T)) := by
    filter_upwards [hE] with k E
    rw [hg]
    exact ContinuousOn.sup continuousOn_const (continuousOn_const.sub (E.heat_int hT hlT))
  have hlim : Tendsto (fun k => ∫ t in T..lam * T, g k t) atTop (𝓝 (∫ t in T..lam * T, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hgc] with k hk
      exact (hk.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [hE] with k E
      refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le hlT] at ht
      have h3 := E.specHeat_nonneg (hT.trans ht.1)
      rw [hg]
      simp only
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (by linarith)
    · refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le hlT] at ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h2 t (hT.trans ht.1) (ht.2.trans hT2)] with k hk
      rw [hg]
      exact (max_eq_left (by linarith)).symm
  rw [intervalIntegral.integral_zero] at hlim
  filter_upwards [h1 T hT hT1, hgc, hE, hlim.eventually (gt_mem_nhds (show 0 < ε / 6 * ((lam - 1) * T) by positivity))] with k k1 k2 E k3
  have c1 := E.heat_int hT hlT
  have i1 : IntervalIntegrable (fun t => specHeat t (Λ k) (U k)) volume T (lam * T) := c1.intervalIntegrable
  have i2 : IntervalIntegrable (g k) volume T (lam * T) := k2.intervalIntegrable
  have h3 : ∫ t in T..lam * T, |specHeat t (Λ k) (U k) - 1| ≤ ∫ t in T..lam * T, ((specHeat t (Λ k) (U k) + (ε / 3 - 1)) + 2 * g k t) := by
    refine intervalIntegral.integral_mono_on hlT ((c1.sub continuousOn_const).abs).intervalIntegrable
      ((i1.add intervalIntegrable_const).add (i2.const_mul _)) fun t _ => ?_
    have h4 : 0 ≤ g k t := by rw [hg]; exact le_max_left _ _
    have h5 : 1 - ε / 6 - specHeat t (Λ k) (U k) ≤ g k t := by rw [hg]; exact le_max_right _ _
    rw [abs_le]; constructor <;> linarith
  rw [intervalIntegral.integral_add (i1.add intervalIntegrable_const) (i2.const_mul _), intervalIntegral.integral_add i1 intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h3
  have h6 := (abs_le.mp k1).2
  rw [tsub_le_iff_right, one_div, inv_mul_eq_div, div_le_iff₀ hlT0] at h6
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hlT0]
  have e : lam * T - T = (lam - 1) * T := by ring
  rw [e] at h3
  have h7 : 0 ≤ ε * ((lam - 1) * T) := by positivity
  nlinarith

theorem heat_measure (hM : HeatMean Λ U) : HeatMeasure Λ U := by
  intro lam hlam η hη
  have hl : 0 < lam - 1 := by linarith
  obtain ⟨T₀, hT₀, h⟩ := hM lam hlam (η ^ 2 / (lam - 1)) (by positivity)
  refine ⟨T₀, hT₀, fun T hT hT0 => ?_⟩
  have hlT : T ≤ lam * T := by nlinarith
  filter_upwards [h T hT hT0, hE] with k k1 E
  have c1 : ContinuousOn (fun t => |specHeat t (Λ k) (U k) - 1|) (Icc T (lam * T)) := by
    have := ((E.heat_int hT hlT).sub (continuousOn_const (c := (1 : ℝ)))).abs
    rwa [uIcc_of_le hlT] at this
  have i1 : IntegrableOn (fun t => |specHeat t (Λ k) (U k) - 1|) (Icc T (lam * T)) := c1.integrableOn_Icc
  have h2 := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun t => abs_nonneg _) i1 η
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlT] at h2
  rw [one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hl] at k1
  have h3 : ∫ t in T..lam * T, |specHeat t (Λ k) (U k) - 1| ≤ η ^ 2 * T := by
    refine le_of_mul_le_mul_right (k1.trans (le_of_eq ?_)) hl; ring
  have h4 : (volume.restrict (Icc T (lam * T))).real {t | η ≤ |specHeat t (Λ k) (U k) - 1|} ≤ η * T := by
    refine le_of_mul_le_mul_left ((h2.trans h3).trans (le_of_eq ?_)) hη; ring
  have h5 : volume {t | t ∈ Icc T (lam * T) ∧ η < |specHeat t (Λ k) (U k) - 1|} ≤
      volume.restrict (Icc T (lam * T)) {t | η ≤ |specHeat t (Λ k) (U k) - 1|} := by
    refine le_trans (measure_mono fun t ht => ?_) (Measure.le_restrict_apply _ _)
    exact ⟨ht.2.le, ht.1⟩
  refine h5.trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top (volume.restrict (Icc T (lam * T))) _)]
  exact ENNReal.ofReal_le_ofReal h4

end

end LJ.Low