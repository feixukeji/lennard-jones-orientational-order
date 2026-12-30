import LJLocal.GenPer
import LJLocal.GenInf
import LJLocal.StatementGenPoint
import LJLocal.Point

/-!
# Stationary point processes, for all exponents
-/

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal

namespace LJ.Gen

open LJ
open LJ.Local (Config Stationary meanCount rotP LatConvex latConf ev)
open OAI.SharpPlanar (hexNat)

/-! ### Measurability of the energy -/

lemma measurable_V (m n : ℝ) : Measurable (V m n) := by
  unfold V
  exact (((measurable_id.pow_const (-m)).const_mul n).sub
    ((measurable_id.pow_const (-n)).const_mul m)).div_const _

lemma sum_offdiag_eq_two_energy {m n : ℝ} {N : ℕ} (x : Fin N → Plane) :
    ∑ i, ∑ j, (if i = j then (0 : ℝ) else V m n (dist (x i) (x j))) = 2 * energy m n x := by
  classical
  unfold energy
  rw [← sum_erase_eq_two (fun i j => V m n (dist (x i) (x j))) (fun i j => by rw [dist_comm])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_erase Finset.univ (a := i)
    (f := fun j => if i = j then (0 : ℝ) else V m n (dist (x i) (x j))) (if_pos rfl)]
  exact Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj).symm

lemma energyIn_eq (m n : ℝ) (S : Config) (M : ℝ) : energyIn m n S M =
    ((∫⁻ x in Metric.closedBall 0 M, ∫⁻ y in Metric.closedBall 0 M,
        (if x = y then 0 else ENNReal.ofReal (V m n (dist x y))) ∂S.meas ∂S.meas).toReal -
      (∫⁻ x in Metric.closedBall 0 M, ∫⁻ y in Metric.closedBall 0 M,
        (if x = y then 0 else ENNReal.ofReal (-V m n (dist x y))) ∂S.meas ∂S.meas).toReal) / 2 := by
  classical
  have h1 : ∀ W : ℝ → ℝ, (∫⁻ x in Metric.closedBall 0 M, ∫⁻ y in Metric.closedBall 0 M,
      (if x = y then 0 else ENNReal.ofReal (W (dist x y))) ∂S.meas ∂S.meas).toReal =
      ∑ i, ∑ j, if i = j then 0 else max (W (dist (S.pts M i) (S.pts M j))) 0 := by
    intro W
    simp only [Config.setLIntegral_ball]
    rw [← Config.sum_pts, ENNReal.toReal_sum fun i _ => ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Config.sum_pts, ENNReal.toReal_sum fun j _ => ?_]
      · refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j
        · rw [if_pos (congrArg _ h), if_pos h, ENNReal.toReal_zero]
        · rw [if_neg fun e => h (S.pts_injective M e), if_neg h, ENNReal.toReal_ofReal']
      · split_ifs <;> simp
    · refine ENNReal.sum_ne_top.mpr fun y _ => ?_
      split_ifs <;> simp
  rw [h1 (V m n), h1 fun r => -V m n r, energyIn, eq_div_iff two_ne_zero, mul_comm,
    ← sum_offdiag_eq_two_energy, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp
  · rcases le_total 0 (V m n (dist (S.pts M i) (S.pts M j))) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring

lemma measurable_energyIn (m n : ℝ) (M : ℝ) : Measurable fun S : Config => energyIn m n S M := by
  have h : ∀ W : ℝ → ℝ, Measurable W → Measurable fun S : Config =>
      ∫⁻ x in Metric.closedBall 0 M, ∫⁻ y in Metric.closedBall 0 M,
        (if x = y then 0 else ENNReal.ofReal (W (dist x y))) ∂S.meas ∂S.meas := by
    intro W hW
    refine Config.measurable_setLIntegral measurable_id ?_ measurableSet_closedBall
    refine Config.measurable_setLIntegral (α := Config × Plane) (c := Prod.fst)
      (f := fun p y => if p.2 = y then 0 else ENNReal.ofReal (W (dist p.2 y))) measurable_fst ?_
      measurableSet_closedBall
    refine Measurable.ite ?_ measurable_const ?_
    · exact measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_snd
    · exact (hW.comp ((measurable_snd.comp measurable_fst).dist measurable_snd)).ennreal_ofReal
  simp only [energyIn_eq]
  exact ((h (V m n) (measurable_V m n)).ennreal_toReal.sub
    (h (fun r => -V m n r) (measurable_V m n).neg).ennreal_toReal).div_const 2


section

variable {m n : ℝ} (hn : 2 < n) (hm : n < m) {P : Measure Config}

include hn hm

lemma e_neg : e m n < 0 := by
  have h := excess_pos hn hm le_rfl (x := fun _ : Fin 1 => (0 : Plane))
    (fun i j _ => Subsingleton.elim i j)
  have h1 : energy m n (fun _ : Fin 1 => (0 : Plane)) = 0 := by
    unfold energy
    refine Finset.sum_eq_zero fun i _ => ?_
    have : Finset.Ioi i = ∅ := by
      ext j; rw [Finset.mem_Ioi, Subsingleton.elim i j]; simp
    rw [this, Finset.sum_empty]
  unfold excess at h
  rw [h1] at h
  push_cast at h
  linarith

lemma excess_pts_nonneg (S : Config) (M : ℝ) : 0 ≤ excess m n (S.pts M) := by
  rw [excess_resc hn hm (S.pts_injective M)]
  exact exc_nonneg _ (resc_injective (spacing_pos hn hm) (S.pts_injective M))

/-- The energy per particle in a disc in terms of the mean excess. -/
lemma meanEnergy_div {M : ℝ} (h0 : meanCount P M ≠ 0) (ht : meanCount P M ≠ ⊤) :
    (∫⁻ S, ENNReal.ofReal (excess m n (S.pts M)) ∂P = ⊤ →
      meanEnergy m n P M / (meanCount P M : EReal) = ⊤) ∧
    (∫⁻ S, ENNReal.ofReal (excess m n (S.pts M)) ∂P ≠ ⊤ →
      meanEnergy m n P M / (meanCount P M : EReal) =
        (((∫⁻ S, ENNReal.ofReal (excess m n (S.pts M)) ∂P).toReal / (meanCount P M).toReal + e m n : ℝ)
          : EReal)) := by
  set D := ∫⁻ S, ENNReal.ofReal (excess m n (S.pts M)) ∂P with hD
  set A := ∫⁻ S, ENNReal.ofReal (energyIn m n S M) ∂P with hA
  set B := ∫⁻ S, ENNReal.ofReal (-energyIn m n S M) ∂P with hB
  set N := meanCount P M with hN
  have he0 := e_neg hn hm
  have hNr : 0 < N.toReal := ENNReal.toReal_pos h0 ht
  have hNe : (N : EReal) = ((N.toReal : ℝ) : EReal) := (EReal.coe_ennreal_toReal ht).symm
  have hex : ∀ S : Config, energyIn m n S M + -e m n * (S.trace M).card = excess m n (S.pts M) := by
    intro S; unfold excess energyIn; ring
  have hBle : B ≤ ENNReal.ofReal (-e m n) * N := by
    rw [hB, hN, meanCount, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun S => ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [hex S, excess_pts_nonneg hn hm S M]
  have hBt : B ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht) hBle
  have hsum : A + ENNReal.ofReal (-e m n) * N = D + B := by
    have hme := measurable_energyIn m n M
    have hm' : Measurable fun S : Config => ENNReal.ofReal (-energyIn m n S M) := hme.neg.ennreal_ofReal
    rw [hA, hB, hD, hN, meanCount, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left hme.ennreal_ofReal, ← lintegral_add_right _ hm']
    refine lintegral_congr fun S => ?_
    have h2 := excess_pts_nonneg hn hm S M
    have h3 : (0 : ℝ) ≤ -e m n * (S.trace M).card :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by linarith), ← hex S]
    rw [← hex S] at h2
    rcases le_total 0 (energyIn m n S M) with h | h
    · rw [ENNReal.ofReal_of_nonpos (show -energyIn m n S M ≤ 0 by linarith), add_zero,
        ENNReal.ofReal_add h h3]
    · rw [ENNReal.ofReal_of_nonpos h, zero_add, ← ENNReal.ofReal_add h2 (by linarith)]
      congr 1; ring
  have hBe : (B : EReal) = ((B.toReal : ℝ) : EReal) := (EReal.coe_ennreal_toReal hBt).symm
  constructor
  · intro hDt
    have hAt : A = ⊤ := by
      by_contra h
      have : A + ENNReal.ofReal (-e m n) * N ≠ ⊤ :=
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

theorem energy_ge (hP : Stationary P) (h0 : 0 < meanCount P 1) (h1 : meanCount P 1 < ⊤) :
    (e m n : EReal) ≤ energyPerParticle m n P := by
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  obtain ⟨g0, g1⟩ := Local.meanCount_good hP h0 h1 hM
  obtain ⟨a1, a2⟩ := meanEnergy_div hn hm g0 g1
  by_cases h : ∫⁻ S, ENNReal.ofReal (excess m n (S.pts M)) ∂P = ⊤
  · rw [a1 h]; exact le_top
  · rw [a2 h, EReal.coe_le_coe_iff]
    have : 0 ≤ (∫⁻ S, ENNReal.ofReal (excess m n (S.pts M)) ∂P).toReal / (meanCount P M).toReal := by
      positivity
    linarith

theorem excess_small (hP : Stationary P) (h0 : 0 < meanCount P 1) (h1 : meanCount P 1 < ⊤)
    (he : energyPerParticle m n P = e m n) (η : ℝ) (hη : 0 < η) :
    ∃ᶠ M : ℝ in atTop,
      ∫⁻ S, ENNReal.ofReal (excess m n (S.pts M)) ∂P ≤ ENNReal.ofReal η * meanCount P M := by
  have h2 : liminf (fun M : ℝ => meanEnergy m n P M / (meanCount P M : EReal)) atTop <
      ((e m n + η : ℝ) : EReal) := by
    change energyPerParticle m n P < _
    rw [he, EReal.coe_lt_coe_iff]; linarith
  refine ((frequently_lt_of_liminf_lt (by isBoundedDefault) h2).and_eventually
    (eventually_ge_atTop 1)).mono ?_
  rintro M ⟨h3, hM⟩
  obtain ⟨g0, g1⟩ := Local.meanCount_good hP h0 h1 hM
  obtain ⟨a1, a2⟩ := meanEnergy_div hn hm g0 g1
  have hNr : 0 < (meanCount P M).toReal := ENNReal.toReal_pos g0 g1
  by_cases h : ∫⁻ S, ENNReal.ofReal (excess m n (S.pts M)) ∂P = ⊤
  · rw [a1 h] at h3; exact absurd h3 not_top_lt
  · rw [a2 h, EReal.coe_lt_coe_iff] at h3
    have h4 : (∫⁻ S, ENNReal.ofReal (excess m n (S.pts M)) ∂P).toReal / (meanCount P M).toReal ≤ η := by
      linarith
    rw [div_le_iff₀ hNr] at h4
    rw [← ENNReal.ofReal_toReal h, ← ENNReal.ofReal_toReal g1, ← ENNReal.ofReal_mul hη.le]
    exact ENNReal.ofReal_le_ofReal h4

/-! ### Lattices -/

omit hn hm in
/-- Exits of a convex set of lattice points. -/
lemma exits_conv_le {S : Finset (ℤ × ℤ)} (hS : LatConvex S) {D : ℕ}
    (hD : ∀ p ∈ S, ∀ q ∈ S, supN (p - q) ≤ D) :
    exits S (1, 0) ≤ D + 1 ∧ exits S (0, 1) ≤ D + 1 ∧ S.card ≤ (D + 1) ^ 2 := by
  classical
  -- a set of integers of small diameter
  have hint : ∀ T : Finset ℤ, (∀ i ∈ T, ∀ j ∈ T, i - j ≤ D) → T.card ≤ D + 1 := by
    intro T hT
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp
    · have h1 : T ⊆ Finset.Icc (T.min' hne) (T.min' hne + D) := fun i hi =>
        Finset.mem_Icc.mpr ⟨T.min'_le i hi, by linarith [hT i hi _ (T.min'_mem hne)]⟩
      refine (Finset.card_le_card h1).trans ?_
      rw [Int.card_Icc]; omega
  have hd1 : ∀ p ∈ S, ∀ q ∈ S, p.1 - q.1 ≤ D ∧ p.2 - q.2 ≤ D := fun p hp q hq => by
    have := hD p hp q hq
    unfold supN at this
    have h1 := (max_le_iff.mp this).1
    have h2 := (max_le_iff.mp this).2
    rw [Prod.fst_sub] at h1
    rw [Prod.snd_sub] at h2
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold exits
    have hinj : InjOn (fun p : ℤ × ℤ => p.2) (S.filter fun p => p - (1, 0) ∉ S : Finset (ℤ × ℤ)) := by
      intro p hp q hq h
      have hp := Finset.mem_filter.mp hp
      have hq := Finset.mem_filter.mp hq
      have h' : p.2 = q.2 := h
      exact Local.exits_inj hS (v := -(1, 0)) hp.1 hq.1 (by rw [← sub_eq_add_neg]; exact hp.2)
        (by rw [← sub_eq_add_neg]; exact hq.2) (c := p.1 - q.1) (by simp) (by simp [h'])
    rw [← Finset.card_image_of_injOn hinj]
    refine hint _ fun i hi j hj => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    exact (hd1 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1).2
  · unfold exits
    have hinj : InjOn (fun p : ℤ × ℤ => p.1) (S.filter fun p => p - (0, 1) ∉ S : Finset (ℤ × ℤ)) := by
      intro p hp q hq h
      have hp := Finset.mem_filter.mp hp
      have hq := Finset.mem_filter.mp hq
      have h' : p.1 = q.1 := h
      exact Local.exits_inj hS (v := -(0, 1)) hp.1 hq.1 (by rw [← sub_eq_add_neg]; exact hp.2)
        (by rw [← sub_eq_add_neg]; exact hq.2) (c := p.2 - q.2) (by simp [h']) (by simp)
    rw [← Finset.card_image_of_injOn hinj]
    refine hint _ fun i hi j hj => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    exact (hd1 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1).1
  · have h1 : S ⊆ (S.image Prod.fst) ×ˢ (S.image Prod.snd) := fun p hp =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    refine (Finset.card_le_card h1).trans ?_
    rw [Finset.card_product, _root_.sq]
    refine Nat.mul_le_mul (hint _ fun i hi j hj => ?_) (hint _ fun i hi j hj => ?_)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
      exact (hd1 p hp q hq).1
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
      exact (hd1 p hp q hq).2

/-- The excess of a lattice in a disc is `o(M²)`, uniformly. -/
lemma excess_lat_le : ∃ g : ℝ → ℝ, Tendsto g atTop (𝓝 0) ∧ ∀ (θ : ℝ) (u : Plane) (S : Config),
    IsLat (spacing m n) θ u S → ∀ M : ℝ, 1 ≤ M → excess m n (S.pts M) ≤ M ^ 2 * g M := by
  classical
  have ha := spacing_pos hn hm
  set a := spacing m n with hadef
  set L := pair hn hm with hL
  have hq := L.hq
  have hB := L.hB
  set H : ℤ × ℤ → ℝ := fun d => L.B * (hexNat d : ℝ) ^ (-L.q) with hH
  have hH0 : ∀ d, 0 ≤ H d := fun d => mul_nonneg hB.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hHz : H 0 = 0 := by
    rw [hH]; dsimp only
    rw [hexNat_zero', Nat.cast_zero, Real.zero_rpow (by linarith), mul_zero]
  have hHs : Summable H := (Local.tsum_nz hHz ((summable_Zs hq).mul_left L.B)).1
  set D : ℝ → ℕ := fun M => ⌈3 * M / a⌉₊ with hD
  set w : ℝ → ℤ × ℤ → ℝ := fun M d => min (2 * supN d * ((D M : ℝ) + 1)) (((D M : ℝ) + 1) ^ 2) /
    M ^ 2 with hw
  -- sizes
  have hDM : ∀ M : ℝ, 1 ≤ M → (D M : ℝ) + 1 ≤ (3 / a + 2) * M := by
    intro M hM
    have h1 : (D M : ℝ) < 3 * M / a + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 3 * M / a = 3 / a * M := by ring
    rw [h2] at h1
    nlinarith
  set c := 3 / a + 2 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨fun M => (∑' d, w M d * H d) / 2, ?_, ?_⟩
  · -- dominated convergence
    have h0 : (0 : ℝ) = (∑' d : ℤ × ℤ, (0 : ℝ)) / 2 := by rw [tsum_zero, zero_div]
    rw [h0]
    refine Tendsto.div_const ?_ 2
    refine tendsto_tsum_of_dominated_convergence (hHs.mul_left (c ^ 2)) (fun d => ?_) ?_
    · have h1 : Tendsto (fun M : ℝ => w M d) atTop (𝓝 0) := by
        have h2 : Tendsto (fun M : ℝ => 2 * (supN d : ℝ) * c * M⁻¹) atTop
            (𝓝 (2 * (supN d : ℝ) * c * 0)) := tendsto_inv_atTop_zero.const_mul _
        rw [mul_zero] at h2
        refine squeeze_zero' (Eventually.of_forall fun M => by rw [hw]; positivity) ?_ h2
        filter_upwards [eventually_ge_atTop 1] with M hM
        have hM0 : 0 < M := by linarith
        rw [hw]; dsimp only
        rw [div_le_iff₀ (by positivity)]
        refine (min_le_left _ _).trans ?_
        have := mul_le_mul_of_nonneg_left (hDM M hM) (show (0 : ℝ) ≤ 2 * supN d by positivity)
        refine this.trans (le_of_eq ?_)
        field_simp
      have := h1.mul_const (H d)
      rwa [zero_mul] at this
    · filter_upwards [eventually_ge_atTop 1] with M hM d
      have hM0 : 0 < M := by linarith
      rw [Real.norm_of_nonneg (mul_nonneg (by rw [hw]; positivity) (hH0 d))]
      refine mul_le_mul_of_nonneg_right ?_ (hH0 d)
      rw [hw]; dsimp only
      rw [div_le_iff₀ (by positivity), ← mul_pow]
      exact (min_le_right _ _).trans (pow_le_pow_left₀ (by positivity) (hDM M hM) 2)
  · intro θ u S hS M hM
    have hM0 : 0 < M := by linarith
    have hfin := Local.finite_lattice ha (A := Metric.closedBall 0 M) Metric.isBounded_closedBall u
    set P0 : Finset (ℤ × ℤ) := hfin.toFinset with hP0
    have hmem : ∀ p, p ∈ P0 ↔ triPoint a p + u ∈ Metric.closedBall 0 M := fun p => by
      rw [hP0, hfin.mem_toFinset]; rfl
    have hconv : LatConvex P0 := Local.latConvex_of_convex (convex_closedBall 0 M) u hmem
    set T := S.trace M with hT
    have hb : Function.Bijective fun p : P0 => (⟨rotP θ (triPoint a p.1 + u), by
        rw [hT, Config.mem_trace, hS]
        refine ⟨⟨p.1, rfl⟩, ?_⟩
        rw [LinearIsometryEquiv.norm_map]
        exact mem_closedBall_zero_iff.mp ((hmem p.1).mp p.2)⟩ : T) := by
      constructor
      · intro p q hpq
        have h0 : rotP θ (triPoint a p.1 + u) = rotP θ (triPoint a q.1 + u) :=
          Subtype.mk.inj hpq
        have := (rotP θ).injective h0
        exact Subtype.ext (triPoint_injective ha.ne' (add_right_cancel this))
      · rintro ⟨y, hy⟩
        have hy' := (S.mem_trace).mp hy
        rw [hS] at hy'
        obtain ⟨⟨p, rfl⟩, hn⟩ := hy'
        refine ⟨⟨p, (hmem p).mpr ?_⟩, rfl⟩
        rw [LinearIsometryEquiv.norm_map] at hn
        exact mem_closedBall_zero_iff.mpr hn
    set f := Equiv.ofBijective _ hb with hf
    set σ : Fin T.card ≃ P0 := T.equivFin.symm.trans f.symm with hσ
    have hpts : ∀ i, S.pts M i = rotP θ (triPoint a (σ i).1 + u) := by
      intro i
      have h1 : f (σ i) = T.equivFin.symm i := by simp [hσ]
      exact (congrArg Subtype.val h1).symm
    have hexc : excess m n (S.pts M) = L.exc (sq a fun i => triPoint a (σ i).1) := by
      rw [excess_eq hn hm (S.pts_injective M)]
      congr 1
      funext i j
      unfold sq
      rw [hpts, hpts, ← map_sub, LinearIsometryEquiv.norm_map, add_sub_add_right_eq_sub]
    rw [hexc]
    refine (exc_sites_le L ha P0 σ hH0 (fun d hd => ?_) hHs).trans ?_
    · have h1 := L.hA
      have h2 : 0 ≤ (hexNat d : ℝ) ^ (-L.p) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      unfold PowPair.v
      rw [hH]; dsimp only
      nlinarith
    have hdiam : ∀ p ∈ P0, ∀ q ∈ P0, supN (p - q) ≤ D M := by
      intro p hp q hq
      have h1 : ‖triPoint a (p - q)‖ ≤ 2 * M := by
        rw [← triPoint_sub, ← add_sub_add_right_eq_sub _ _ u]
        refine (norm_sub_le _ _).trans ?_
        linarith [mem_closedBall_zero_iff.mp ((hmem p).mp hp),
          mem_closedBall_zero_iff.mp ((hmem q).mp hq)]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [norm_triPoint_sq] at h2
      have h3 := mul_le_mul_of_nonneg_left (supN_sq_le (p - q)) (sq_nonneg a)
      have h4 : (supN (p - q) : ℝ) ≤ 3 * M / a := by
        rw [le_div_iff₀ ha]
        refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
        nlinarith [sq_nonneg M]
      exact_mod_cast h4.trans (Nat.le_ceil _)
    obtain ⟨g1, g2, g3⟩ := exits_conv_le hconv hdiam
    have hex : ∀ d, (exits P0 d : ℝ) ≤ M ^ 2 * w M d := by
      intro d
      rw [hw]; dsimp only
      rw [mul_div_cancel₀ _ (by positivity)]
      refine le_min ?_ ?_
      · exact_mod_cast exits_le P0 g1 g2 d
      · exact_mod_cast (exits_le_card P0 d).trans g3
    have hw1 : ∀ d, w M d ≤ c ^ 2 := fun d => by
      rw [hw]; dsimp only
      rw [div_le_iff₀ (by positivity), ← mul_pow]
      exact (min_le_right _ _).trans (pow_le_pow_left₀ (by positivity) (hDM M hM) 2)
    have hw0 : ∀ d, 0 ≤ w M d := fun d => by rw [hw]; positivity
    have s1 : Summable fun d => M ^ 2 * (w M d * H d) :=
      (Summable.of_nonneg_of_le (fun d => mul_nonneg (hw0 d) (hH0 d))
        (fun d => mul_le_mul_of_nonneg_right (hw1 d) (hH0 d)) (hHs.mul_left (c ^ 2))).mul_left _
    have hle : ∀ d, exits P0 d * H d ≤ M ^ 2 * (w M d * H d) := fun d => by
      have h5 := mul_le_mul_of_nonneg_right (hex d) (hH0 d)
      rwa [mul_assoc (M ^ 2)] at h5
    have h1 : ∑' d, exits P0 d * H d ≤ ∑' d, M ^ 2 * (w M d * H d) :=
      Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le
        (fun d => mul_nonneg (Nat.cast_nonneg _) (hH0 d)) hle s1) s1
    rw [tsum_mul_left] at h1
    linarith

/-- Lattices have energy per particle `e`. -/
theorem energy_of_lattice (hP : Stationary P) (h0 : 0 < meanCount P 1) (h1 : meanCount P 1 < ⊤)
    (hS : ∀ᵐ S ∂P, S.1 = ∅ ∨ ∃ θ u, IsLat (spacing m n) θ u S) : energyPerParticle m n P = e m n := by
  haveI := hP.prob
  refine le_antisymm ?_ (energy_ge hn hm hP h0 h1)
  obtain ⟨l, hl, hcount⟩ := Local.exists_intensity hP h1
  set v := (volume : Measure Plane) (Metric.ball (0 : Plane) 1) with hv
  have hlv : 0 < (l * v).toReal := by
    refine ENNReal.toReal_pos ?_ (ENNReal.mul_ne_top hl Local.volume_unit_top)
    have := hcount 1 zero_le_one
    rw [one_pow, ENNReal.ofReal_one, one_mul] at this
    rw [← this]; exact h0.ne'
  obtain ⟨g, hg, hgb⟩ := excess_lat_le hn hm
  have hD : ∀ M : ℝ, 1 ≤ M →
      ∫⁻ S, ENNReal.ofReal (excess m n (S.pts M)) ∂P ≤ ENNReal.ofReal (M ^ 2 * |g M|) := by
    intro M hM
    have h2 : ∀ᵐ S ∂P, ENNReal.ofReal (excess m n (S.pts M)) ≤ ENNReal.ofReal (M ^ 2 * |g M|) := by
      filter_upwards [hS] with S h
      refine ENNReal.ofReal_le_ofReal ?_
      rcases h with h | ⟨θ, u, hl⟩
      · have hT : S.trace M = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
          have := (S.mem_trace.mp hx).1
          rw [h] at this; exact this
        have : excess m n (S.pts M) = 0 := by
          have hc : (S.trace M).card = 0 := by rw [hT]; rfl
          haveI : IsEmpty (Fin (S.trace M).card) := by rw [hc]; infer_instance
          unfold excess energy
          rw [Finset.univ_eq_empty, Finset.sum_empty, hc]; simp
        rw [this]; positivity
      · refine (hgb θ u S hl M hM).trans ?_
        exact mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg M)
    refine (lintegral_mono_ae h2).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  -- compare with every `e + η`
  refine le_of_forall_gt_imp_ge_of_dense fun z hz => ?_
  obtain ⟨y, hy1, hy2⟩ := EReal.exists_between_coe_real hz
  rw [EReal.coe_lt_coe_iff] at hy1
  refine le_trans ?_ hy2.le
  refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
  have hyp : 0 < y - e m n := by linarith
  have hsm : ∀ᶠ M in atTop, |g M| < (l * v).toReal * (y - e m n) := by
    have := (hg.abs).eventually_lt_const (u := (l * v).toReal * (y - e m n))
      (by rw [abs_zero]; positivity)
    exact this
  filter_upwards [eventually_ge_atTop 1, hsm] with M hM hM2
  obtain ⟨g0, g1⟩ := Local.meanCount_good hP h0 h1 hM
  have hDt : ∫⁻ S, ENNReal.ofReal (excess m n (S.pts M)) ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hD M hM)
  rw [(meanEnergy_div hn hm g0 g1).2 hDt, EReal.coe_le_coe_iff]
  have hN : (meanCount P M).toReal = (l * v).toReal * M ^ 2 := by
    rw [hcount M (by linarith), ← mul_assoc, mul_comm l, mul_assoc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), mul_comm]
  have hDr : (∫⁻ S, ENNReal.ofReal (excess m n (S.pts M)) ∂P).toReal ≤ M ^ 2 * |g M| :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hD M hM)
  have hM0 : 0 < M := by linarith
  have h2 : (∫⁻ S, ENNReal.ofReal (excess m n (S.pts M)) ∂P).toReal / (meanCount P M).toReal ≤
      y - e m n := by
    rw [hN, div_le_iff₀ (by positivity)]
    refine hDr.trans ?_
    have := mul_le_mul_of_nonneg_left hM2.le (sq_nonneg M)
    linarith
  linarith

/-! ### Scaled configurations -/

omit hn hm in
/-- The configuration `c S`. -/
noncomputable def scl (c : ℝ) (hc : 0 < c) (S : Config) : Config :=
  ⟨(fun x => c • x) '' S.1, fun r => by
    refine ((S.2 (r / c)).image fun x => c • x).subset ?_
    rintro _ ⟨⟨x, hx, rfl⟩, h⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at h ⊢
    dsimp only at h
    rw [norm_smul, Real.norm_of_nonneg hc.le] at h
    rw [le_div_iff₀ hc]; linarith⟩

omit hn hm in
lemma scl_scl {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (h : d * c = 1) (S : Config) :
    scl d hd (scl c hc S) = S := by
  refine Subtype.ext ?_
  change (fun x => d • x) '' ((fun x => c • x) '' S.1) = S.1
  rw [image_image]
  simp only [smul_smul, h, one_smul, image_id']

omit hn hm in
lemma scl_shift {c : ℝ} (hc : 0 < c) (z : Plane) (S : Config) :
    scl c hc (S.shift z) = (scl c hc S).shift (c • z) := by
  refine Subtype.ext ?_
  change (fun x => c • x) '' ((fun x => x + z) '' S.1) =
    (fun x => x + c • z) '' ((fun x => c • x) '' S.1)
  rw [image_image, image_image]
  simp only [smul_add]

omit hn hm in
lemma scl_nonempty {c : ℝ} (hc : 0 < c) (S : Config) : (scl c hc S).1.Nonempty ↔ S.1.Nonempty :=
  image_nonempty

omit hn hm in
lemma measurable_scl {c : ℝ} (hc : 0 < c) : Measurable (scl c hc) := by
  refine Config.measurable_of_meas fun B hB => ?_
  have hB' : MeasurableSet {x : Plane | c • x ∈ B} := (measurable_const_smul c) hB
  have h : ∀ S : Config, (scl c hc S).meas B = S.meas {x | c • x ∈ B} := by
    intro S
    have hinj : Function.Injective fun x : Plane => c • x := smul_right_injective Plane hc.ne'
    rw [Config.meas_apply _ hB, Config.meas_apply _ hB',
      ← Measure.count_injective_image hinj ({x | c • x ∈ B} ∩ S.1)]
    congr 1
    ext y
    constructor
    · rintro ⟨h1, ⟨x, hx, rfl⟩⟩; exact ⟨x, ⟨h1, hx⟩, rfl⟩
    · rintro ⟨x, ⟨h1, hx⟩, rfl⟩; exact ⟨h1, ⟨x, hx, rfl⟩⟩
  simp only [h]
  exact Config.measurable_meas_set measurable_id (measurable_snd hB')

omit hn hm in
lemma stationary_scl {c : ℝ} (hc : 0 < c) (hP : Stationary P) : Stationary (P.map (scl c hc)) := by
  haveI := hP.prob
  have hm := measurable_scl hc
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hP.prob, fun z => ?_⟩
  rw [Measure.map_map (Config.measurable_shift' z) hm]
  have h1 : Config.shift z ∘ scl c hc = scl c hc ∘ Config.shift (c⁻¹ • z) := by
    funext S
    rw [Function.comp_apply, Function.comp_apply, scl_shift, smul_smul, mul_inv_cancel₀ hc.ne',
      one_smul]
  rw [h1, ← Measure.map_map hm (Config.measurable_shift' _), hP.shift]

/-! ### Almost sure lattices -/

omit hn hm in
/-- Vectors whose length is not close to the length of a lattice vector. -/
def offShell (a : ℝ) (k : ℕ) : Set Plane :=
  {v | ‖v‖ ≤ k ∧ ∀ p, 1 / ((k : ℝ) + 1) < |‖v‖ - ‖triPoint a p‖|}

omit hn hm in
lemma measurableSet_offShell (a : ℝ) (k : ℕ) : MeasurableSet (offShell a k) := by
  have h : offShell a k = {v : Plane | ‖v‖ ≤ k} ∩
      ⋂ p : ℤ × ℤ, {v | 1 / ((k : ℝ) + 1) < |‖v‖ - ‖triPoint a p‖|} := by
    ext v; simp [offShell]
  rw [h]
  refine (measurableSet_le measurable_norm measurable_const).inter (MeasurableSet.iInter fun p => ?_)
  exact measurableSet_lt measurable_const (measurable_norm.sub_const _).norm

theorem ae_lattice (hP : Stationary P) (h0 : 0 < meanCount P 1) (h1 : meanCount P 1 < ⊤)
    (he : energyPerParticle m n P = e m n) :
    ∀ᵐ S ∂P, S.1 = ∅ ∨ ∃ θ u, IsLat (spacing m n) θ u S := by
  classical
  have ha := spacing_pos hn hm
  have hA := aLJ_pos
  set a := spacing m n with hadef
  set c := aLJ / a with hc
  have hc0 : 0 < c := div_pos hA ha
  have hca : c * a = aLJ := div_mul_cancel₀ _ ha.ne'
  have hsmall := excess_small hn hm hP h0 h1 he
  obtain ⟨K, hK, hloc⟩ := localOrder m n hn hm
  rw [← hadef] at hloc
  -- a constant for given `R` and `ε`
  have hloc' : ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x : Fin N → Plane),
      Function.Injective x → ((Finset.univ.filter fun i => ¬ Regular a R ε x i).card : ℝ) ≤
        C * excess m n x := by
    intro R ε hR hε
    have hε'0 : 0 < min ε (a / 4) := lt_min hε (by positivity)
    have hR' : 0 < max R a := lt_max_of_lt_left hR
    refine ⟨K * max R a ^ 6 * (min ε (a / 4) ^ 2)⁻¹, by positivity, fun N x hx => ?_⟩
    refine le_trans ?_ (hloc R _ hR hε'0 (min_le_right _ _) N x hx)
    unfold nDefective
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_)
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, fun h => hi.2 (h.mono (min_le_left _ _))⟩
  obtain ⟨C1, hC1, hl1⟩ := hloc' (1.3 * a) (a / 201) (by positivity) (by positivity)
  have b1 := Local.no_bad_of (fun _ x => excess m n x) hP h1 hsmall
    (U := Metric.closedBall 0 (1.2 * a)) measurableSet_closedBall
    (ρ := 1.2 * a) (by positivity) subset_rfl 7 hC1 (by
      intro N x hx
      refine le_trans ?_ (hl1 N x hx)
      refine Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_)
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, fun h => hi.2 ?_⟩
      have h2 := (regular_iff ha _ _ x i).mp h
      rw [← hc] at h2
      have h3 := Local.hexagonal_of_good (le_of_eq (by rw [← hca]; ring))
        (le_of_eq (by rw [← hca]; ring)) h2
      rw [← Local.card_of_hexagonal h3]
      congr 1
      refine Finset.filter_congr fun j _ => ?_
      have e : resc a x j - resc a x i = c • (x j - x i) := by rw [smul_sub]; rfl
      rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, e, norm_smul,
        Real.norm_of_nonneg hc0.le, ← hca, show 1.2 * (c * a) = c * (1.2 * a) by ring,
        mul_le_mul_iff_right₀ hc0])
  have b2 : ∀ k : ℕ, ∀ᵐ S ∂P, ∀ x ∈ S.1, S.meas {y | y - x ∈ offShell a (k + 1)} = 0 := by
    intro k
    obtain ⟨C, hC, hl⟩ := hloc' ((k + 1 : ℕ) : ℝ) (1 / (((k + 1 : ℕ) : ℝ) + 1))
      (by positivity) (by positivity)
    have := Local.no_bad_of (fun _ x => excess m n x) hP h1 hsmall (U := offShell a (k + 1))
      (measurableSet_offShell _ _) (ρ := ((k + 1 : ℕ) : ℝ)) (by positivity)
      (fun v hv => mem_closedBall_zero_iff.mpr hv.1) 0 hC (by
        intro N x hx
        refine le_trans ?_ (hl N x hx)
        refine Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_)
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨hi.1, fun h => hi.2 ?_⟩
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro j - ⟨h1, h2⟩
        obtain ⟨Q, σ, h3, h4⟩ := h
        obtain ⟨p, hp, rfl⟩ := h4 j h1
        have h5 := (h3 p hp).trans (min_le_left _ _)
        have h6 := (abs_norm_sub_norm_le _ _).trans h5
        rw [Q.norm_map] at h6
        exact absurd (h2 p) (not_lt.mpr h6))
    simpa using this
  filter_upwards [b1, ae_all_iff.mpr b2] with S c1 c2
  by_cases hne : S.1.Nonempty
  swap
  · exact Or.inl (not_nonempty_iff_eq_empty.mp hne)
  right
  obtain ⟨θ, u, hS⟩ := Local.eq_latConf (scl c hc0 S) ((scl_nonempty hc0 S).mpr hne) (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    dsimp only
    refine Local.exists_length fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (max ‖y - x‖ (c / ε))
    have hk1 := (le_max_left _ _).trans_lt hk
    have hk2 := (le_max_right _ _).trans_lt hk
    have h3 := c2 k x hx
    have hmo : MeasurableSet {y | y - x ∈ offShell a (k + 1)} :=
      (measurable_id.sub_const x) (measurableSet_offShell a (k + 1))
    rw [S.meas_apply hmo, Measure.count_eq_zero_iff] at h3
    have h4 : y - x ∉ offShell a (k + 1) := fun h => by
      have : y ∈ {y | y - x ∈ offShell a (k + 1)} ∩ S.1 := ⟨h, hy⟩
      rw [h3] at this; exact this
    have h5 : ∃ p, |‖y - x‖ - ‖triPoint a p‖| ≤ 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
      by_contra hcon
      push Not at hcon
      exact h4 ⟨by push_cast; linarith, hcon⟩
    obtain ⟨p, hp⟩ := h5
    refine ⟨p, ?_⟩
    have e1 : ‖ev p‖ = c * ‖triPoint a p‖ := by
      rw [show ev p = triPoint aLJ p from rfl, triPoint_resc ha, ← hc, norm_smul,
        Real.norm_of_nonneg hc0.le]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc0.le, e1, ← mul_sub, abs_mul,
      abs_of_pos hc0]
    have hk0 : (0 : ℝ) < k := (by positivity : 0 < c / ε).trans hk2
    refine (mul_le_mul_of_nonneg_left hp hc0.le).trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hk2
    push_cast
    nlinarith) (by
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    have h3 := c1 x hx
    have e : {y | y - x ∈ Metric.closedBall 0 (1.2 * a)} ∩ S.1 =
        {y ∈ S.1 | ‖y - x‖ ≤ 1.2 * a} := by
      ext y
      simp only [mem_inter_iff, mem_ofPred_eq, mem_closedBall_zero_iff]
      exact and_comm
    have hmo : MeasurableSet {y | y - x ∈ Metric.closedBall 0 (1.2 * a)} :=
      (measurable_id.sub_const x) measurableSet_closedBall
    rw [S.meas_apply hmo, e] at h3
    have h4 : {y ∈ S.1 | ‖y - x‖ ≤ 1.2 * a}.Finite := by
      refine (S.2 (‖x‖ + 1.2 * a)).subset ?_
      rintro y ⟨hy, hyx⟩
      refine ⟨hy, mem_closedBall_zero_iff.mpr ?_⟩
      have := norm_le_norm_add_norm_sub' y x
      linarith
    rw [Measure.count_apply_finite _ h4] at h3
    have h5 : {y ∈ S.1 | ‖y - x‖ ≤ 1.2 * a}.ncard = 7 := by
      rw [ncard_eq_toFinset_card _ h4]; exact_mod_cast h3
    rw [← h5, ← ncard_image_of_injective {y ∈ S.1 | ‖y - x‖ ≤ 1.2 * a}
      (smul_right_injective Plane hc0.ne')]
    congr 1
    ext z
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hz⟩
      refine ⟨y, ⟨hy, ?_⟩, rfl⟩
      dsimp only at hz
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc0.le, ← hca,
        show 1.2 * (c * a) = c * (1.2 * a) by ring, mul_le_mul_iff_right₀ hc0] at hz
      exact hz
    · rintro ⟨y, ⟨hy, hz⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, ?_⟩
      dsimp only
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc0.le, ← hca,
        show 1.2 * (c * a) = c * (1.2 * a) by ring, mul_le_mul_iff_right₀ hc0]
      exact hz)
  have hinv : c⁻¹ * c = 1 := inv_mul_cancel₀ hc0.ne'
  refine ⟨θ, c⁻¹ • u, ?_⟩
  have h2 := congrArg Subtype.val (scl_scl hc0 (inv_pos.mpr hc0) hinv S)
  rw [hS] at h2
  unfold IsLat
  rw [← h2]
  change (fun x => c⁻¹ • x) '' (range fun p : ℤ × ℤ => rotP θ (triPoint aLJ p + u)) = _
  rw [← range_comp]
  congr 1; funext p
  change c⁻¹ • rotP θ (triPoint aLJ p + u) = rotP θ (triPoint a p + c⁻¹ • u)
  rw [← map_smul, smul_add, triPoint_resc ha, ← hc, smul_smul, hinv, one_smul]

/-! ### The law -/

omit hn hm in
lemma isLat_scl {a : ℝ} (ha : 0 < a) {θ : ℝ} {u : Plane} {S : Config} (h : IsLat a θ u S) :
    scl (aLJ / a) (div_pos aLJ_pos ha) S = latConf θ ((aLJ / a) • u) := by
  refine Subtype.ext ?_
  change (fun x => (aLJ / a) • x) '' S.1 =
    range fun p : ℤ × ℤ => rotP θ (triPoint aLJ p + (aLJ / a) • u)
  rw [h, ← range_comp]
  congr 1; funext p
  change (aLJ / a) • rotP θ (triPoint a p + u) = _
  rw [← map_smul, smul_add, triPoint_resc ha]

omit hn hm in
lemma isLat_latConf {a : ℝ} (ha : 0 < a) (θ : ℝ) (u : Plane) :
    IsLat a θ u (scl (aLJ / a)⁻¹ (inv_pos.mpr (div_pos aLJ_pos ha)) (latConf θ ((aLJ / a) • u))) := by
  have hinv : (aLJ / a)⁻¹ * (aLJ / a) = 1 := inv_mul_cancel₀ (div_pos aLJ_pos ha).ne'
  unfold IsLat
  change (fun x => (aLJ / a)⁻¹ • x) ''
    (range fun p : ℤ × ℤ => rotP θ (triPoint aLJ p + (aLJ / a) • u)) = _
  rw [← range_comp]
  congr 1; funext p
  change (aLJ / a)⁻¹ • rotP θ (triPoint aLJ p + (aLJ / a) • u) = rotP θ (triPoint a p + u)
  rw [← map_smul, triPoint_resc ha, ← smul_add, smul_smul, hinv, one_smul]

omit hn hm in
lemma cond_cell {a : ℝ} (ha : 0 < a) : (ProbabilityTheory.cond (volume : Measure Plane)
    Local.cell).map (fun x => (aLJ / a)⁻¹ • x) = ProbabilityTheory.cond volume (cell a) := by
  have hc := div_pos aLJ_pos ha
  set c := aLJ / a with hcdef
  have hinv : c⁻¹ * c = 1 := inv_mul_cancel₀ hc.ne'
  have hm : Measurable fun x : Plane => c⁻¹ • x := measurable_const_smul _
  have hpre : (fun x : Plane => c⁻¹ • x) ⁻¹' (cell a) = Local.cell := by
    ext x
    rw [mem_preimage]
    unfold cell Local.cell
    rw [mem_ofPred_eq, mem_ofPred_eq]
    refine exists_congr fun s => exists_congr fun t => ?_
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => ?_
    rw [triPoint_resc ha, triPoint_resc ha, ← hcdef, smul_comm s c, smul_comm t c, ← smul_add]
    constructor
    · intro h; rw [← h, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    · intro h; rw [h, smul_smul, hinv, one_smul]
  have hcm : MeasurableSet (cell a) := by
    have h1 : cell a = (fun x : Plane => c • x) ⁻¹' Local.cell := by
      rw [← hpre, ← preimage_comp]
      ext x
      rw [mem_preimage, Function.comp_apply, smul_smul, hinv, one_smul]
    rw [h1]; exact (measurable_const_smul c) Local.measurableSet_cell
  have hvol : ∀ A : Set Plane, volume ((fun x : Plane => c⁻¹ • x) ⁻¹' A) =
      ENNReal.ofReal (c ^ 2) * volume A := by
    intro A
    rw [Measure.addHaar_preimage_smul _ (inv_ne_zero hc.ne')]
    simp only [finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv]
    rw [abs_of_pos (by positivity)]
  have hk0 : ENNReal.ofReal (c ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hkt : ENNReal.ofReal (c ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  ext A hA
  rw [Measure.map_apply hm hA, cond_apply Local.measurableSet_cell, cond_apply hcm, ← hpre,
    ← preimage_inter, hvol, hvol, ENNReal.mul_inv (Or.inl hk0) (Or.inl hkt)]
  calc _ = (ENNReal.ofReal (c ^ 2))⁻¹ * ENNReal.ofReal (c ^ 2) *
        ((volume (cell a))⁻¹ * volume (cell a ∩ A)) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hk0 hkt, one_mul]

omit hn hm in
theorem law_of_lattice {a : ℝ} (ha : 0 < a) (hP : Stationary P)
    (hS : ∀ᵐ S ∂P, S.1 = ∅ ∨ ∃ θ u, IsLat a θ u S) :
    ∃ L : ℝ × Plane → Config, (∀ q, IsLat a q.1 q.2 (L q)) ∧ ∃ ν : Measure ℝ,
      P.restrict {S | S.1.Nonempty} =
        (ν.prod (ProbabilityTheory.cond volume (cell a))).map L := by
  have hc := div_pos aLJ_pos ha
  set c := aLJ / a with hcdef
  have hinv : c⁻¹ * c = 1 := inv_mul_cancel₀ hc.ne'
  have hci := inv_pos.mpr hc
  have m1 := measurable_scl hc
  have m2 := measurable_scl hci
  have hP' := stationary_scl hc hP
  haveI := hP.prob
  have hS' : ∀ᵐ S ∂(P.map (scl c hc)), S.1 = ∅ ∨ ∃ θ u, S = latConf θ u := by
    have hmeq : P = (P.map (scl c hc)).map (scl c⁻¹ hci) := by
      rw [Measure.map_map m2 m1]
      have : scl c⁻¹ hci ∘ scl c hc = id := funext fun S => scl_scl hc hci hinv S
      rw [this, Measure.map_id]
    have h1 := hS
    rw [hmeq] at h1
    have h2 := ae_of_ae_map m2.aemeasurable h1
    filter_upwards [h2] with S h3
    have h4 : scl c hc (scl c⁻¹ hci S) = S := scl_scl hci hc (mul_inv_cancel₀ hc.ne') S
    rcases h3 with h3 | ⟨θ, u, h3⟩
    · left
      by_contra hne
      have := (scl_nonempty hci S).mpr (nonempty_iff_ne_empty.mpr hne)
      rw [h3] at this; exact not_nonempty_empty this
    · right
      exact ⟨θ, c • u, by rw [← h4]; exact isLat_scl ha h3⟩
  obtain ⟨ν, hν, hlaw⟩ := Local.law_of_lattice' hP' hS'
  haveI := hν
  have hcm := Local.measurableSet_cell
  haveI : IsProbabilityMeasure (ProbabilityTheory.cond (volume : Measure Plane) Local.cell) :=
    ⟨by rw [cond_apply hcm, inter_univ,
      ENNReal.inv_mul_cancel Local.volume_cell_pos Local.volume_cell_top]⟩
  have mL : Measurable fun q : ℝ × Plane => scl c⁻¹ hci (latConf q.1 (c • q.2)) :=
    m2.comp (Local.measurable_latConf.comp (measurable_fst.prodMk (measurable_snd.const_smul c)))
  refine ⟨fun q => scl c⁻¹ hci (latConf q.1 (c • q.2)), fun q => isLat_latConf ha q.1 q.2, ν, ?_⟩
  have hg : Measurable fun x : Plane => c⁻¹ • x := measurable_const_smul _
  have hne : (scl c hc) ⁻¹' {S : Config | S.1.Nonempty} = {S | S.1.Nonempty} := by
    ext S; exact scl_nonempty hc S
  have hneM : MeasurableSet {S : Config | S.1.Nonempty} := by
    have h1 : Measurable fun S : Config => S.meas univ :=
      Config.measurable_meas_set (B := fun _ => univ) measurable_id (by simp)
    have h2 : {S : Config | S.1.Nonempty} = {S | S.meas univ = 0}ᶜ := by
      ext S
      rw [mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq, S.meas_apply MeasurableSet.univ, univ_inter,
        Measure.count_eq_zero_iff, nonempty_iff_ne_empty]
    rw [h2]
    exact (h1 (measurableSet_singleton 0)).compl
  calc P.restrict {S | S.1.Nonempty}
      = ((P.restrict {S | S.1.Nonempty}).map (scl c hc)).map (scl c⁻¹ hci) := by
        rw [Measure.map_map m2 m1]
        have : scl c⁻¹ hci ∘ scl c hc = id := funext fun S => scl_scl hc hci hinv S
        rw [this, Measure.map_id]
    _ = ((P.map (scl c hc)).restrict {S | S.1.Nonempty}).map (scl c⁻¹ hci) := by
        rw [Measure.restrict_map m1 hneM, hne]
    _ = (ν.prod (ProbabilityTheory.cond volume Local.cell)).map
          (fun q => scl c⁻¹ hci (latConf q.1 q.2)) := by
        rw [hlaw, Measure.map_map m2 Local.measurable_latConf]; rfl
    _ = ((ν.map id).prod ((ProbabilityTheory.cond volume Local.cell).map fun x => c⁻¹ • x)).map
          (fun q => scl c⁻¹ hci (latConf q.1 (c • q.2))) := by
        rw [Measure.map_prod_map _ _ measurable_id hg, Measure.map_map mL (measurable_id.prodMap hg)]
        congr 1
        funext q
        change _ = scl c⁻¹ hci (latConf q.1 (c • (c⁻¹ • q.2)))
        rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    _ = _ := by rw [Measure.map_id, cond_cell ha]

end

/-- Theorem 1.3 (c) for all exponents. -/
theorem stationaryGround : StationaryGround := fun _ _ hn hm _ hP h0 h1 =>
  ⟨energy_ge hn hm hP h0 h1, fun he =>
    ⟨ae_lattice hn hm hP h0 h1 he,
      law_of_lattice (spacing_pos hn hm) hP (ae_lattice hn hm hP h0 h1 he)⟩,
    energy_of_lattice hn hm hP h0 h1⟩

end LJ.Gen
