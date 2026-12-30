import LJLocal.PointBasic
import LJLocal.PointLat
import LJLocal.Defects
import LJLocal.Unconditional
import LJLocal.CanonHard

/-!
# Stationary point processes: the energy per particle and the absence of defects
-/

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal

namespace LJ.Local

open LJ
open OAI.SharpPlanar (hexNat)

variable {P : Measure Config}

/-! ### Counting -/

namespace Config

variable (S : Config)

lemma meas_eq_card {M : ℝ} {B : Set Plane} [DecidablePred (· ∈ B)] (hB : MeasurableSet B)
    (h : ∀ x ∈ S.1, x ∈ B → ‖x‖ ≤ M) :
    S.meas B = (((S.trace M).filter (· ∈ B)).card : ℝ≥0∞) := by
  rw [S.meas_apply hB, ← Measure.count_apply_finset]
  congr 1
  ext x
  rw [Finset.coe_filter, mem_inter_iff, mem_setOf_eq, mem_trace]
  exact ⟨fun hx => ⟨⟨hx.2, h x hx.2 hx.1⟩, hx.1⟩, fun hx => ⟨hx.2, hx.1.1⟩⟩

lemma meas_shift_set {B : Set Plane} (hB : MeasurableSet B) (z : Plane) :
    (S.shift z).meas B = S.meas {x | x + z ∈ B} := by
  have h2 : MeasurableSet {x : Plane | x + z ∈ B} := (measurable_id.add_const z) hB
  rw [← lintegral_indicator_one hB, meas_shift, ← lintegral_indicator_one h2]
  rfl

lemma card_filter_pts {M : ℝ} (q : Plane → Prop) [DecidablePred q] :
    (Finset.univ.filter fun i => q (S.pts M i)).card = ((S.trace M).filter q).card := by
  classical
  rw [← Finset.card_image_of_injective _ (S.pts_injective M)]
  congr 1
  ext x
  rw [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨S.pts_mem M i, (Finset.mem_filter.mp hi).2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨i, rfl⟩ := S.exists_pts h1
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩

end Config

lemma volume_ball_eq {r : ℝ} (hr : 0 ≤ r) : (volume : Measure Plane) (Metric.closedBall 0 r) =
    ENNReal.ofReal (r ^ 2) * volume (Metric.ball (0 : Plane) 1) := by
  rw [Measure.addHaar_closedBall _ _ hr]; simp

lemma volume_unit_pos : (volume : Measure Plane) (Metric.ball (0 : Plane) 1) ≠ 0 :=
  (Metric.measure_ball_pos _ _ one_pos).ne'

lemma volume_unit_top : (volume : Measure Plane) (Metric.ball (0 : Plane) 1) ≠ ⊤ :=
  measure_ball_lt_top.ne

/-- The intensity. -/
lemma exists_intensity (hP : Stationary P) (h1 : meanCount P 1 < ⊤) :
    ∃ l : ℝ≥0∞, l ≠ ⊤ ∧ ∀ M, 0 ≤ M →
      meanCount P M = l * (ENNReal.ofReal (M ^ 2) * volume (Metric.ball (0 : Plane) 1)) := by
  have hg : Measurable (Function.uncurry fun (_ : Config) (_ : Plane) => (1 : ℝ≥0∞)) :=
    measurable_const
  haveI := campbell_invariant hP hg fun _ _ _ => rfl
  have hb : ∀ M, campbell P (fun _ _ => 1) (Metric.closedBall 0 M) = meanCount P M := by
    intro M
    rw [campbell_apply hg measurableSet_closedBall]
    refine lintegral_congr fun S => ?_
    rw [setLIntegral_one, S.meas_ball]
  obtain ⟨l, hl, he⟩ := eq_smul_volume (campbell P fun _ _ => 1) (by rw [hb]; exact h1.ne)
  refine ⟨l, hl, fun M hM => ?_⟩
  rw [← hb, he, Measure.smul_apply, smul_eq_mul, volume_ball_eq hM]

/-- If the mean excess is `o(M²)` along a sequence, then almost surely every local count that is
controlled by the excess has the lattice value. -/
theorem no_bad_of (E : ∀ N : ℕ, (Fin N → Plane) → ℝ) (hP : Stationary P) (h1 : meanCount P 1 < ⊤)
    (hlim : ∀ η : ℝ, 0 < η → ∃ᶠ M : ℝ in atTop,
      ∫⁻ S, ENNReal.ofReal (E _ (S.pts M)) ∂P ≤ ENNReal.ofReal η * meanCount P M)
    {U : Set Plane} [DecidablePred (· ∈ U)] (hU : MeasurableSet U) {ρ : ℝ} (hρ : 0 < ρ)
    (hUρ : U ⊆ Metric.closedBall 0 ρ) (n : ℕ) {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ (N : ℕ) (x : Fin N → Plane), Function.Injective x →
      ((Finset.univ.filter fun i => (Finset.univ.filter fun j => x j - x i ∈ U).card ≠ n).card : ℝ)
        ≤ C * E N x) :
    ∀ᵐ S ∂P, ∀ x ∈ S.1, S.meas {y | y - x ∈ U} = (n : ℝ≥0∞) := by
  classical
  set G : Set (Config × Plane) := {p | p.1.meas {y | y - p.2 ∈ U} ≠ n} with hG
  have hUx : ∀ x : Plane, MeasurableSet {y : Plane | y - x ∈ U} := fun x =>
    (measurable_id.sub_const x) hU
  have hGm : MeasurableSet G := by
    have h2 : Measurable fun p : Config × Plane => p.1.meas {y | y - p.2 ∈ U} := by
      refine Config.measurable_meas_set measurable_fst ?_
      exact (measurable_snd.sub (measurable_snd.comp measurable_fst)) hU
    exact (measurableSet_eq_fun h2 measurable_const).compl
  set g : Config → Plane → ℝ≥0∞ := fun S x => G.indicator 1 (S, x) with hgd
  have hg : Measurable (Function.uncurry g) := measurable_one.indicator hGm
  have hs : ∀ S z x, g (S.shift z) (x + z) = g S x := by
    intro S z x
    have e : (S.shift z).meas {y | y - (x + z) ∈ U} = S.meas {y | y - x ∈ U} := by
      rw [S.meas_shift_set (hUx _)]
      congr 1; ext y
      rw [mem_setOf_eq, mem_setOf_eq, mem_setOf_eq, add_sub_add_right_eq_sub]
    simp only [hgd, indicator, hG, mem_setOf_eq, e]
    rfl
  haveI := campbell_invariant hP hg hs
  obtain ⟨l, hl, hcount⟩ := exists_intensity hP h1
  have hle1 : ∀ S x, g S x ≤ 1 := fun S x => indicator_le_self' (fun _ _ => zero_le) _
  -- the mark is controlled by the excess
  have hmark : ∀ M, ∀ S : Config, ∫⁻ x in Metric.closedBall 0 (M - ρ), g S x ∂S.meas ≤
      ENNReal.ofReal C * ENNReal.ofReal (E _ (S.pts M)) := by
    intro M S
    rw [S.setLIntegral_ball, ← ENNReal.ofReal_mul hC0.le]
    set bad : Plane → Prop := fun x => ((S.trace M).filter fun y => y - x ∈ U).card ≠ n with hbad
    have h2 : ∑ x ∈ S.trace (M - ρ), g S x ≤ ∑ x ∈ S.trace M, if bad x then 1 else 0 := by
      refine (Finset.sum_le_sum fun x hx => ?_).trans (Finset.sum_le_sum_of_subset fun x hx => ?_)
      · have hx' := (S.mem_trace.mp hx).2
        have e : S.meas {y | y - x ∈ U} = (((S.trace M).filter fun y => y - x ∈ U).card : ℝ≥0∞) := by
          refine S.meas_eq_card (hUx x) fun y _ hy => ?_
          have h3 := mem_closedBall_zero_iff.mp (hUρ hy)
          have h4 := norm_le_norm_add_norm_sub' y x
          linarith
        by_cases hb : bad x
        · rw [if_pos hb]; exact hle1 S x
        · rw [if_neg hb]
          refine le_of_eq (indicator_of_notMem ?_ _)
          rw [hG, mem_setOf_eq, not_not, e]
          exact_mod_cast not_not.mp hb
      · rw [S.mem_trace] at hx ⊢
        exact ⟨hx.1, hx.2.trans (by linarith)⟩
    refine h2.trans ?_
    rw [Finset.sum_boole, ← S.card_filter_pts]
    have h3 := hC _ (S.pts M) (S.pts_injective M)
    have h4 : (Finset.univ.filter fun i => bad (S.pts M i)) =
        Finset.univ.filter fun i => (Finset.univ.filter fun j => S.pts M j - S.pts M i ∈ U).card ≠ n := by
      refine Finset.filter_congr fun i _ => ?_
      rw [hbad, S.card_filter_pts fun y => y - S.pts M i ∈ U]
    rw [h4, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal h3
  -- the density of bad points vanishes
  have hball : ∀ r, campbell P g (Metric.closedBall 0 r) ≤ meanCount P r := by
    intro r
    rw [campbell_apply hg measurableSet_closedBall]
    refine lintegral_mono fun S => ?_
    refine (lintegral_mono fun x => hle1 S x).trans ?_
    rw [setLIntegral_one, S.meas_ball]
  obtain ⟨c, hc, he⟩ := eq_smul_volume (campbell P g) (ne_top_of_le_ne_top h1.ne (hball 1))
  set v := (volume : Measure Plane) (Metric.ball (0 : Plane) 1) with hv
  have hv0 : v ≠ 0 := volume_unit_pos
  have hvt : v ≠ ⊤ := volume_unit_top
  have hc0 : c = 0 := by
    have key : ∀ η : ℝ, 0 < η → c ≤ ENNReal.ofReal η * (ENNReal.ofReal (4 * C) * l) := by
      intro η hη
      obtain ⟨M, hM, hMρ⟩ := ((hlim η hη).and_eventually (eventually_ge_atTop (2 * ρ))).exists
      have hM0 : 0 < M - ρ := by linarith
      have h2 : campbell P g (Metric.closedBall 0 (M - ρ)) ≤
          ENNReal.ofReal C * (ENNReal.ofReal η * meanCount P M) := by
        rw [campbell_apply hg measurableSet_closedBall]
        refine (lintegral_mono (hmark M)).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right hM _
      rw [he, Measure.smul_apply, smul_eq_mul, volume_ball_eq hM0.le, hcount M (by linarith)] at h2
      have h3 : ENNReal.ofReal (M ^ 2) ≤ 4 * ENNReal.ofReal ((M - ρ) ^ 2) := by
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith
      set w := ENNReal.ofReal ((M - ρ) ^ 2) * v with hw
      have hw0 : w ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' hv0
      have hwt : w ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvt
      refine (ENNReal.mul_le_mul_iff_left hw0 hwt).mp (h2.trans ?_)
      calc ENNReal.ofReal C * (ENNReal.ofReal η * (l * (ENNReal.ofReal (M ^ 2) * v)))
          ≤ ENNReal.ofReal C * (ENNReal.ofReal η * (l * (4 * ENNReal.ofReal ((M - ρ) ^ 2) * v))) := by
            gcongr
        _ = ENNReal.ofReal η * (ENNReal.ofReal (4 * C) * l) * w := by
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), hw,
              show ENNReal.ofReal 4 = 4 by simp]
            ring
    set K := ENNReal.ofReal (4 * C) * l with hK
    have hKt : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hl
    by_contra hne
    have hcr : 0 < c.toReal := ENNReal.toReal_pos hne hc
    have h2 := key (c.toReal / (2 * (K.toReal + 1))) (by positivity)
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKt) h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h3
    have h4 : c.toReal / (2 * (K.toReal + 1)) * K.toReal ≤ c.toReal / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [ENNReal.toReal_nonneg (a := K)]
    linarith
  have huniv : campbell P g univ = 0 := by rw [he, hc0, zero_smul]; rfl
  rw [campbell_apply hg MeasurableSet.univ] at huniv
  simp only [Measure.restrict_univ] at huniv
  have hm : Measurable fun S : Config => ∫⁻ x, g S x ∂S.meas :=
    Config.measurable_lintegral measurable_id hg
  filter_upwards [(lintegral_eq_zero_iff hm).mp huniv] with S hS x hx
  rw [Pi.zero_apply, S.lintegral_meas, ENNReal.tsum_eq_zero] at hS
  have h2 := hS ⟨x, hx⟩
  by_contra hb
  have h3 : g S x = 1 := indicator_of_mem (show (S, x) ∈ G from hb) _
  rw [h3] at h2
  exact one_ne_zero h2

/-- The case of the `(12,6)` excess. -/
theorem no_bad (hP : Stationary P) (h1 : meanCount P 1 < ⊤)
    (hlim : ∀ η : ℝ, 0 < η → ∃ᶠ M : ℝ in atTop,
      ∫⁻ S, ENNReal.ofReal (excess (S.pts M)) ∂P ≤ ENNReal.ofReal η * meanCount P M)
    {U : Set Plane} [DecidablePred (· ∈ U)] (hU : MeasurableSet U) {ρ : ℝ} (hρ : 0 < ρ)
    (hUρ : U ⊆ Metric.closedBall 0 ρ) (n : ℕ) {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ (N : ℕ) (x : Fin N → Plane), Function.Injective x →
      ((Finset.univ.filter fun i => (Finset.univ.filter fun j => x j - x i ∈ U).card ≠ n).card : ℝ)
        ≤ C * excess x) :
    ∀ᵐ S ∂P, ∀ x ∈ S.1, S.meas {y | y - x ∈ U} = (n : ℝ≥0∞) :=
  no_bad_of (fun _ x => excess x) hP h1 hlim hU hρ hUρ n hC0 hC

/-! ### The energy per particle -/

lemma excess_pts_nonneg (S : Config) (M : ℝ) : 0 ≤ excess (S.pts M) := by
  obtain ⟨D⟩ := exists_localData
  exact excess_nonneg D.toAuxData (S.pts_injective M)

lemma meanCount_mono {M M' : ℝ} (h : M ≤ M') : meanCount P M ≤ meanCount P M' := by
  refine lintegral_mono fun S => ?_
  refine Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_)
  rw [S.mem_trace] at hx ⊢
  exact ⟨hx.1, hx.2.trans h⟩

/-- The energy per particle in a disc in terms of the mean excess. -/
lemma meanEnergy_div {M : ℝ} (h0 : meanCount P M ≠ 0) (ht : meanCount P M ≠ ⊤) :
    (∫⁻ S, ENNReal.ofReal (excess (S.pts M)) ∂P = ⊤ →
      meanEnergy P M / (meanCount P M : EReal) = ⊤) ∧
    (∫⁻ S, ENNReal.ofReal (excess (S.pts M)) ∂P ≠ ⊤ →
      meanEnergy P M / (meanCount P M : EReal) =
        (((∫⁻ S, ENNReal.ofReal (excess (S.pts M)) ∂P).toReal / (meanCount P M).toReal + eTri : ℝ)
          : EReal)) := by
  set D := ∫⁻ S, ENNReal.ofReal (excess (S.pts M)) ∂P with hD
  set A := ∫⁻ S, ENNReal.ofReal (S.energyIn M) ∂P with hA
  set B := ∫⁻ S, ENNReal.ofReal (-S.energyIn M) ∂P with hB
  set N := meanCount P M with hN
  have he0 := eTri_neg
  have hNr : 0 < N.toReal := ENNReal.toReal_pos h0 ht
  have hNe : (N : EReal) = ((N.toReal : ℝ) : EReal) := (EReal.coe_ennreal_toReal ht).symm
  have hex : ∀ S : Config, S.energyIn M + -eTri * (S.trace M).card = excess (S.pts M) := by
    intro S; unfold excess Config.energyIn; ring
  have hBle : B ≤ ENNReal.ofReal (-eTri) * N := by
    rw [hB, hN, meanCount, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun S => ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [hex S, excess_pts_nonneg S M]
  have hBt : B ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht) hBle
  have hsum : A + ENNReal.ofReal (-eTri) * N = D + B := by
    have hm := Config.measurable_energyIn M
    have hm' : Measurable fun S : Config => ENNReal.ofReal (-S.energyIn M) := hm.neg.ennreal_ofReal
    rw [hA, hB, hD, hN, meanCount, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left hm.ennreal_ofReal, ← lintegral_add_right _ hm']
    refine lintegral_congr fun S => ?_
    have h2 := excess_pts_nonneg S M
    have h3 : (0 : ℝ) ≤ -eTri * (S.trace M).card :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by linarith), ← hex S]
    rw [← hex S] at h2
    rcases le_total 0 (S.energyIn M) with h | h
    · rw [ENNReal.ofReal_of_nonpos (show -S.energyIn M ≤ 0 by linarith), add_zero,
        ENNReal.ofReal_add h h3]
    · rw [ENNReal.ofReal_of_nonpos h, zero_add, ← ENNReal.ofReal_add h2 (by linarith)]
      congr 1; ring
  have hBe : (B : EReal) = ((B.toReal : ℝ) : EReal) := (EReal.coe_ennreal_toReal hBt).symm
  constructor
  · intro hDt
    have hAt : A = ⊤ := by
      by_contra h
      have : A + ENNReal.ofReal (-eTri) * N ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨h, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht⟩
      rw [hsum, hDt, top_add] at this
      exact this rfl
    unfold meanEnergy
    rw [← hA, ← hB, hAt, EReal.coe_ennreal_top, hBe, EReal.top_sub_coe, hNe]
    exact EReal.top_div_of_pos_ne_top (by exact_mod_cast hNr) (EReal.coe_ne_top _)
  · intro hDt
    have hAt : A ≠ ⊤ := by
      intro h
      rw [h, top_add] at hsum
      exact ENNReal.add_ne_top.mpr ⟨hDt, hBt⟩ hsum.symm
    have h2 := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add hAt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht),
      ENNReal.toReal_add hDt hBt, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith)] at h2
    unfold meanEnergy
    rw [← hA, ← hB, hBe, ← EReal.coe_ennreal_toReal hAt, hNe, ← EReal.coe_sub, ← EReal.coe_div]
    congr 1
    field_simp
    linarith

/-- The mean number of points in large discs is positive and finite. -/
lemma meanCount_good (hP : Stationary P) (h0 : 0 < meanCount P 1) (h1 : meanCount P 1 < ⊤)
    {M : ℝ} (hM : 1 ≤ M) : meanCount P M ≠ 0 ∧ meanCount P M ≠ ⊤ := by
  refine ⟨(h0.trans_le (meanCount_mono hM)).ne', ?_⟩
  obtain ⟨l, hl, h⟩ := exists_intensity hP h1
  rw [h M (by linarith)]
  exact ENNReal.mul_ne_top hl (ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_unit_top)

theorem energy_ge (hP : Stationary P) (h0 : 0 < meanCount P 1) (h1 : meanCount P 1 < ⊤) :
    (eTri : EReal) ≤ energyPerParticle P := by
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  obtain ⟨g0, g1⟩ := meanCount_good hP h0 h1 hM
  obtain ⟨a1, a2⟩ := meanEnergy_div g0 g1
  by_cases h : ∫⁻ S, ENNReal.ofReal (excess (S.pts M)) ∂P = ⊤
  · rw [a1 h]; exact le_top
  · rw [a2 h, EReal.coe_le_coe_iff]
    have : 0 ≤ (∫⁻ S, ENNReal.ofReal (excess (S.pts M)) ∂P).toReal / (meanCount P M).toReal := by
      positivity
    linarith

theorem excess_small (hP : Stationary P) (h0 : 0 < meanCount P 1) (h1 : meanCount P 1 < ⊤)
    (he : energyPerParticle P = eTri) (η : ℝ) (hη : 0 < η) :
    ∃ᶠ M : ℝ in atTop,
      ∫⁻ S, ENNReal.ofReal (excess (S.pts M)) ∂P ≤ ENNReal.ofReal η * meanCount P M := by
  have h2 : liminf (fun M : ℝ => meanEnergy P M / (meanCount P M : EReal)) atTop <
      ((eTri + η : ℝ) : EReal) := by
    change energyPerParticle P < _
    rw [he, EReal.coe_lt_coe_iff]; linarith
  refine ((frequently_lt_of_liminf_lt (by isBoundedDefault) h2).and_eventually
    (eventually_ge_atTop 1)).mono ?_
  rintro M ⟨h3, hM⟩
  obtain ⟨g0, g1⟩ := meanCount_good hP h0 h1 hM
  obtain ⟨a1, a2⟩ := meanEnergy_div g0 g1
  have hNr : 0 < (meanCount P M).toReal := ENNReal.toReal_pos g0 g1
  by_cases h : ∫⁻ S, ENNReal.ofReal (excess (S.pts M)) ∂P = ⊤
  · rw [a1 h] at h3; exact absurd h3 not_top_lt
  · rw [a2 h, EReal.coe_lt_coe_iff] at h3
    have h4 : (∫⁻ S, ENNReal.ofReal (excess (S.pts M)) ∂P).toReal / (meanCount P M).toReal ≤ η := by
      linarith
    rw [div_le_iff₀ hNr] at h4
    rw [← ENNReal.ofReal_toReal h, ← ENNReal.ofReal_toReal g1, ← ENNReal.ofReal_mul hη.le]
    exact ENNReal.ofReal_le_ofReal h4

/-! ### Defects vanish -/

lemma HexAt.injective {κ : Type*} {y : κ → Plane} {i : κ} {ν : Fin 6 → κ}
    (h : HexAt (1 / 50) y i ν) : Function.Injective ν := by
  have ha := aLJ_pos
  obtain ⟨Q, hQ⟩ := h.near_frame
  intro k l hkl
  have h1 := hQ k
  have h2 := hQ l
  rw [← hkl] at h2
  have h3 : ‖ev (eu k - eu l)‖ < aLJ := by
    have e : Q (ev (eu k - eu l)) = (y (ν k) - y i - Q (ev (eu l))) -
        (y (ν k) - y i - Q (ev (eu k))) := by
      rw [show ev (eu k - eu l) = ev (eu k) - ev (eu l) from (triPoint_sub aLJ _ _).symm, map_sub]
      abel
    rw [← Q.norm_map, e]
    refine (norm_sub_le _ _).trans_lt ?_
    linarith
  have h4 : eu k - eu l = 0 := by
    by_contra hne
    have := norm_triPoint_ge aLJ_pos ⟨eu k - eu l, hne⟩
    exact absurd h3 (not_lt.mpr this)
  exact (by decide : ∀ k l : Fin 6, eu k - eu l = 0 → k = l) k l h4

lemma card_of_hexagonal {N : ℕ} {x : Fin N → Plane} {i : Fin N}
    (h : Hexagonal (1 / 50) x i) [DecidablePred (· ∈ Metric.closedBall (0 : Plane) (1.2 * aLJ))] :
    (Finset.univ.filter fun j => x j - x i ∈ Metric.closedBall 0 (1.2 * aLJ)).card = 7 := by
  classical
  have ha := aLJ_pos
  obtain ⟨ν, hν⟩ := h
  have e : (Finset.univ.filter fun j => x j - x i ∈ Metric.closedBall 0 (1.2 * aLJ)) =
      insert i (Finset.univ.image ν) := by
    ext j
    rw [Finset.mem_filter, mem_closedBall_zero_iff, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨-, hj⟩
      by_cases hji : j = i
      · exact Or.inl hji
      · obtain ⟨k, hk⟩ := hν.cover j hji (by linarith)
        exact Or.inr ⟨k, Finset.mem_univ _, hk⟩
    · rintro (rfl | ⟨k, -, rfl⟩)
      · refine ⟨Finset.mem_univ _, ?_⟩
        rw [sub_self, norm_zero]; positivity
      · refine ⟨Finset.mem_univ _, ?_⟩
        refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
        have := (abs_le.mp (hν.len k)).2
        nlinarith [pow_pos ha 2]
  rw [e, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hν.injective]
  · simp
  · rw [Finset.mem_image]
    rintro ⟨k, -, hk⟩
    exact hν.ne k hk

/-- Vectors whose length is not close to the length of a lattice vector. -/
def offShell (k : ℕ) : Set Plane :=
  {v | ‖v‖ ≤ k ∧ ∀ p, 1 / ((k : ℝ) + 1) < |‖v‖ - ‖ev p‖|}

lemma measurableSet_offShell (k : ℕ) : MeasurableSet (offShell k) := by
  have h : offShell k = {v : Plane | ‖v‖ ≤ k} ∩
      ⋂ p : ℤ × ℤ, {v | 1 / ((k : ℝ) + 1) < |‖v‖ - ‖ev p‖|} := by
    ext v; simp [offShell]
  rw [h]
  refine (measurableSet_le measurable_norm measurable_const).inter (MeasurableSet.iInter fun p => ?_)
  exact measurableSet_lt measurable_const (measurable_norm.sub_const _).norm

lemma card_offShell {k : ℕ} (hk : 1 ≤ k) {N : ℕ} {x : Fin N → Plane} {i : Fin N}
    (h : Good k (1 / ((k : ℝ) + 1)) x i) [DecidablePred (· ∈ offShell k)] :
    (Finset.univ.filter fun j => x j - x i ∈ offShell k).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro j - ⟨h1, h2⟩
  obtain ⟨Q, π, h3, h4⟩ := h
  obtain ⟨p, hp, rfl⟩ := h4 j h1
  have h5 := (h3 p hp).trans (min_le_left _ _)
  have h6 := (abs_norm_sub_norm_le _ _).trans h5
  rw [Q.norm_map] at h6
  exact absurd (h2 p) (not_lt.mpr h6)

/-- Almost surely, the configuration is empty or a lattice. -/
theorem ae_lattice (hP : Stationary P) (h0 : 0 < meanCount P 1) (h1 : meanCount P 1 < ⊤)
    (he : energyPerParticle P = eTri) : ∀ᵐ S ∂P, S.1 = ∅ ∨ ∃ θ u, S = latConf θ u := by
  classical
  have ha := aLJ_pos
  have hsmall := excess_small hP h0 h1 he
  have b1 := no_bad hP h1 hsmall (U := Metric.closedBall 0 (1.2 * aLJ)) measurableSet_closedBall
    (ρ := 1.2 * aLJ) (by positivity) subset_rfl 7 (C := 4.01e7) (by norm_num) (by
      intro N x hx
      refine le_trans ?_ (card_nonhexagonal_le x hx)
      refine Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_)
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, fun h => hi.2 (card_of_hexagonal h)⟩)
  have b2 : ∀ k : ℕ, ∀ᵐ S ∂P, ∀ x ∈ S.1, S.meas {y | y - x ∈ offShell (k + 1)} = 0 := by
    intro k
    obtain ⟨C, hC, hloc⟩ := localOrder ((k + 1 : ℕ) : ℝ) (1 / (((k + 1 : ℕ) : ℝ) + 1))
      (by positivity) (by positivity)
    have := no_bad hP h1 hsmall (U := offShell (k + 1)) (measurableSet_offShell _)
      (ρ := ((k + 1 : ℕ) : ℝ)) (by positivity)
      (fun v hv => mem_closedBall_zero_iff.mpr hv.1) 0 hC (by
        intro N x hx
        refine le_trans ?_ (hloc N x hx)
        unfold nBad
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        refine Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_)
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, fun h => hi.2 (card_offShell (Nat.le_add_left 1 k) h)⟩)
    simpa using this
  filter_upwards [b1, ae_all_iff.mpr b2] with S c1 c2
  by_cases hne : S.1.Nonempty
  swap
  · exact Or.inl (not_nonempty_iff_eq_empty.mp hne)
  right
  refine eq_latConf S hne (fun x hx y hy => ?_) fun x hx => ?_
  · -- distances
    by_contra hcon
    push Not at hcon
    -- finitely many lattice lengths are relevant
    set r := ‖y - x‖ with hr
    have hfin : {p : ℤ × ℤ | triPoint aLJ p + 0 ∈ Metric.closedBall (0 : Plane) (r + 1)}.Finite :=
      finite_lattice ha Metric.isBounded_closedBall 0
    obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℤ × ℤ, ε ≤ |r - ‖ev p‖| := by
      have hne' : (insert (1 : ℝ) (hfin.toFinset.image fun p => |r - ‖ev p‖|)).Nonempty :=
        Finset.insert_nonempty _ _
      refine ⟨(insert (1 : ℝ) (hfin.toFinset.image fun p => |r - ‖ev p‖|)).min' hne', ?_, ?_⟩
      · rw [Finset.lt_min'_iff]
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact one_pos
        · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz
          exact abs_pos.mpr (sub_ne_zero.mpr (hcon p))
      · intro p
        by_cases hp : ‖ev p‖ ≤ r + 1
        · refine Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ?_))
          rw [hfin.mem_toFinset, mem_setOf_eq, add_zero, mem_closedBall_zero_iff]
          exact hp
        · refine (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans ?_
          rw [abs_sub_comm]
          refine le_trans ?_ (le_abs_self _)
          linarith [not_le.mp hp]
    obtain ⟨k, hk⟩ := exists_nat_gt (max r (1 / ε))
    have hk1 := (le_max_left _ _).trans_lt hk
    have hk2 := (le_max_right _ _).trans_lt hk
    have h3 := c2 k x hx
    have hmo : MeasurableSet {y | y - x ∈ offShell (k + 1)} :=
      (measurable_id.sub_const x) (measurableSet_offShell (k + 1))
    rw [S.meas_apply hmo, Measure.count_eq_zero_iff] at h3
    have h4 : y ∈ {y | y - x ∈ offShell (k + 1)} ∩ S.1 := by
      refine ⟨⟨?_, fun p => ?_⟩, hy⟩
      · push_cast; linarith
      · refine lt_of_lt_of_le ?_ (hε' p)
        have hk0 : (0 : ℝ) < k := (by positivity : 0 < 1 / ε).trans hk2
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hε] at hk2
        push_cast
        nlinarith
    rw [h3] at h4
    exact h4
  · have h3 := c1 x hx
    have e : {y | y - x ∈ Metric.closedBall 0 (1.2 * aLJ)} ∩ S.1 =
        {y ∈ S.1 | ‖y - x‖ ≤ 1.2 * aLJ} := by
      ext y
      simp only [mem_inter_iff, mem_setOf_eq, mem_closedBall_zero_iff]
      exact and_comm
    have hmo : MeasurableSet {y | y - x ∈ Metric.closedBall 0 (1.2 * aLJ)} :=
      (measurable_id.sub_const x) measurableSet_closedBall
    rw [S.meas_apply hmo] at h3
    have h4 : {y ∈ S.1 | ‖y - x‖ ≤ 1.2 * aLJ}.Finite := by
      refine (S.2 (‖x‖ + 1.2 * aLJ)).subset ?_
      rintro y ⟨hy, hyx⟩
      refine ⟨hy, mem_closedBall_zero_iff.mpr ?_⟩
      have := norm_le_norm_add_norm_sub' y x
      linarith
    have h5 : Measure.count {y ∈ S.1 | ‖y - x‖ ≤ 1.2 * aLJ} = ((7 : ℕ) : ℝ≥0∞) := by
      rw [← e]; exact h3
    rw [Measure.count_apply_finite _ h4] at h5
    rw [ncard_eq_toFinset_card _ h4]
    exact_mod_cast h5

/-! ### The converse -/

lemma energy_equiv {N N' : ℕ} (σ : Fin N ≃ Fin N') (x : Fin N' → Plane) :
    energy (fun i => x (σ i)) = energy x := by
  have h1 := sum_offdiag_eq_two_energy (fun i => x (σ i))
  have h2 := sum_offdiag_eq_two_energy x
  have h3 : ∑ i, ∑ j, (if i = j then (0 : ℝ) else V (dist (x (σ i)) (x (σ j)))) =
      ∑ i, ∑ j, if i = j then (0 : ℝ) else V (dist (x i) (x j)) := by
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [σ.injective.eq_iff]
  linarith

/-- The excess of a lattice in a disc is at most of the order of the radius. -/
lemma excess_latConf_le (θ : ℝ) (u : Plane) {M : ℝ} (hM : 0 ≤ M) :
    excess ((latConf θ u).pts M) ≤ 115.5 * A6 * (4 * M / (√3 * aLJ) + 1) := by
  classical
  have ha := aLJ_pos
  have h3 : 0 < √3 := by positivity
  have hfin := finite_lattice ha (A := Metric.closedBall 0 M) Metric.isBounded_closedBall u
  set P0 : Finset (ℤ × ℤ) := hfin.toFinset with hP0
  have hmem : ∀ p, p ∈ P0 ↔ triPoint aLJ p + u ∈ Metric.closedBall 0 M := fun p => by
    rw [hP0, hfin.mem_toFinset]; rfl
  have hconv : LatConvex P0 := latConvex_of_convex (convex_closedBall 0 M) u hmem
  set T := (latConf θ u).trace M with hT
  have hb : Function.Bijective fun p : P0 => (⟨rotP θ (triPoint aLJ p.1 + u), by
      rw [hT, Config.mem_trace]
      refine ⟨⟨p.1, rfl⟩, ?_⟩
      rw [LinearIsometryEquiv.norm_map]
      exact mem_closedBall_zero_iff.mp ((hmem p.1).mp p.2)⟩ : T) := by
    constructor
    · intro p q hpq
      have h0 : rotP θ (triPoint aLJ p.1 + u) = rotP θ (triPoint aLJ q.1 + u) :=
        Subtype.mk.inj hpq
      have := (rotP θ).injective h0
      exact Subtype.ext (triPoint_injective ha (add_right_cancel this))
    · rintro ⟨y, hy⟩
      have hy' := ((latConf θ u).mem_trace).mp hy
      obtain ⟨⟨p, rfl⟩, hn⟩ := hy'
      refine ⟨⟨p, (hmem p).mpr ?_⟩, rfl⟩
      rw [LinearIsometryEquiv.norm_map] at hn
      exact mem_closedBall_zero_iff.mpr hn
  set f := Equiv.ofBijective _ hb with hf
  set e : Fin P0.card ≃ P0 := P0.equivFin.symm with he
  set σ : Fin T.card ≃ Fin P0.card := T.equivFin.symm.trans (f.symm.trans e.symm) with hσ
  have hpts : ∀ i, (latConf θ u).pts M i = rotP θ (triPoint aLJ (e (σ i)).1 + u) := by
    intro i
    have h1 : f (e (σ i)) = T.equivFin.symm i := by simp [hσ]
    have h2 := congrArg Subtype.val h1
    exact h2.symm
  have hcard : T.card = P0.card := by simpa using Fintype.card_congr σ
  have hE : excess ((latConf θ u).pts M) = excess fun i => triPoint aLJ (e i).1 := by
    unfold excess
    congr 1
    · rw [← energy_equiv σ]
      unfold energy
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hpts, hpts, LinearIsometryEquiv.dist_map, dist_add_right]
    · rw [show (latConf θ u).trace M = T from rfl, hcard]
  have hspc : spc 1 = aLJ := by simp [spc]
  have h := excess_lattice_le (N := P0.card) le_rfl one_le_two hconv
    (D := 4 * M / (√3 * aLJ)) (by positivity) (fun p hp q hq v => by
      have h1 : |cross (ev v) (ev p - ev q)| ≤ ‖ev v‖ * ‖ev p - ev q‖ := cross_abs_le _ _
      have h2 : cross (ev v) (ev p - ev q) = √3 / 2 * aLJ ^ 2 * ((dt v p - dt v q : ℤ) : ℝ) := by
        have : cross (ev v) (ev p - ev q) = cross (ev v) (ev p) - cross (ev v) (ev q) := by
          unfold cross; rw [PiLp.sub_apply, PiLp.sub_apply]; ring
        rw [this, cross_ev, cross_ev]; push_cast; ring
      have h4 : ‖ev p - ev q‖ ≤ 2 * M := by
        have e1 : ev p - ev q = (triPoint aLJ p + u) - (triPoint aLJ q + u) := by
          rw [add_sub_add_right_eq_sub]
        rw [e1]
        refine (norm_sub_le _ _).trans ?_
        have a1 := mem_closedBall_zero_iff.mp ((hmem p).mp hp)
        have a2 := mem_closedBall_zero_iff.mp ((hmem q).mp hq)
        linarith
      have h5 : ‖ev v‖ = aLJ * √(hexNat v) := norm_triPoint ha.le v
      rw [h2, h5] at h1
      have h6 := (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
      rw [show √(hexNat v : ℝ) * (4 * M / (√3 * aLJ)) = √(hexNat v : ℝ) * (4 * M) / (√3 * aLJ) by
        ring, le_div_iff₀ (by positivity)]
      have h7 : aLJ * (((dt v p - dt v q : ℤ) : ℝ) * (√3 * aLJ)) ≤
          aLJ * (√(hexNat v : ℝ) * (4 * M)) := by linarith
      exact le_of_mul_le_mul_left h7 ha) e
  rw [hspc] at h
  rw [hE]
  refine h.trans (le_of_eq ?_)
  ring

/-- Lattices have energy per particle `e`. -/
theorem energy_of_lattice (hP : Stationary P) (h0 : 0 < meanCount P 1) (h1 : meanCount P 1 < ⊤)
    (hS : ∀ᵐ S ∂P, S.1 = ∅ ∨ ∃ θ u, S = latConf θ u) : energyPerParticle P = eTri := by
  have ha := aLJ_pos
  have hA := A6_pos
  haveI := hP.prob
  refine le_antisymm ?_ (energy_ge hP h0 h1)
  obtain ⟨l, hl, hcount⟩ := exists_intensity hP h1
  set v := (volume : Measure Plane) (Metric.ball (0 : Plane) 1) with hv
  have hlv : 0 < (l * v).toReal := by
    refine ENNReal.toReal_pos ?_ (ENNReal.mul_ne_top hl volume_unit_top)
    have := hcount 1 zero_le_one
    rw [one_pow, ENNReal.ofReal_one, one_mul] at this
    rw [← this]; exact h0.ne'
  set K := 115.5 * A6 * (4 / (√3 * aLJ) + 1) with hK
  have hK0 : 0 < K := by positivity
  have hD : ∀ M : ℝ, 1 ≤ M →
      ∫⁻ S, ENNReal.ofReal (excess (S.pts M)) ∂P ≤ ENNReal.ofReal (K * M) := by
    intro M hM
    have h2 : ∀ᵐ S ∂P, ENNReal.ofReal (excess (S.pts M)) ≤ ENNReal.ofReal (K * M) := by
      filter_upwards [hS] with S h
      refine ENNReal.ofReal_le_ofReal ?_
      rcases h with h | ⟨θ, u, rfl⟩
      · have hT : S.trace M = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
          have := (S.mem_trace.mp hx).1
          rw [h] at this; exact this
        have : excess (S.pts M) = 0 := by
          have hc : (S.trace M).card = 0 := by rw [hT]; rfl
          haveI : IsEmpty (Fin (S.trace M).card) := by rw [hc]; infer_instance
          unfold excess energy
          rw [Finset.univ_eq_empty, Finset.sum_empty, hc]; simp
        rw [this]; positivity
      · refine (excess_latConf_le θ u (by linarith)).trans ?_
        have e : 115.5 * A6 * (4 * M / (√3 * aLJ) + 1) =
            115.5 * A6 * (4 / (√3 * aLJ)) * M + 115.5 * A6 := by ring
        have e' : K * M = 115.5 * A6 * (4 / (√3 * aLJ)) * M + 115.5 * A6 * M := by rw [hK]; ring
        rw [e, e']
        have := mul_le_mul_of_nonneg_left hM (show 0 ≤ 115.5 * A6 by positivity)
        linarith
    refine (lintegral_mono_ae h2).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  -- compare with every `e + η`
  refine le_of_forall_gt_imp_ge_of_dense fun z hz => ?_
  obtain ⟨y, hy1, hy2⟩ := EReal.exists_between_coe_real hz
  rw [EReal.coe_lt_coe_iff] at hy1
  refine le_trans ?_ hy2.le
  refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (K / ((l * v).toReal * (y - eTri)))] with M hM hM2
  obtain ⟨g0, g1⟩ := meanCount_good hP h0 h1 hM
  have hDt : ∫⁻ S, ENNReal.ofReal (excess (S.pts M)) ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hD M hM)
  rw [(meanEnergy_div g0 g1).2 hDt, EReal.coe_le_coe_iff]
  have hN : (meanCount P M).toReal = (l * v).toReal * M ^ 2 := by
    rw [hcount M (by linarith), ← mul_assoc, mul_comm l, mul_assoc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), mul_comm]
  have hDr : (∫⁻ S, ENNReal.ofReal (excess (S.pts M)) ∂P).toReal ≤ K * M :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hD M hM)
  have hyp : 0 < y - eTri := by linarith
  have h2 : (∫⁻ S, ENNReal.ofReal (excess (S.pts M)) ∂P).toReal / (meanCount P M).toReal ≤
      y - eTri := by
    rw [hN, div_le_iff₀ (by positivity)]
    refine hDr.trans ?_
    rw [div_le_iff₀ (by positivity)] at hM2
    have := mul_le_mul_of_nonneg_right hM2 (show 0 ≤ M by linarith)
    linarith
  linarith

end LJ.Local
