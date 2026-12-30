import LJLow.WallsU

/-!
# Theorem 1.3: hard walls

The lower bound for the partition function, and the proof of `HardWallEquipartition` in `LJLow/StatementWalls.lean`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace LJ.Low

open LJ LowStatement Local
open OAI.SharpPlanar (hexNat)

/-- The boundary of a convex piece of the lattice. -/
lemma bdr_exits {ℓ : ℝ} (hℓ : 0 < ℓ) (r : ℝ) : ∃ F : Finset Site, 0 ∉ F ∧ ∀ S : Finset Site,
    (bdr ℓ r S).card ≤ ∑ v ∈ F, (S.filter fun p => p + v ∉ S).card := by
  classical
  have h1 := finite_lattice hℓ (Metric.isBounded_closedBall (x := (0 : Plane)) (r := r)) 0
  refine ⟨h1.toFinset.erase 0, Finset.notMem_erase _ _, fun S => ?_⟩
  refine (Finset.card_le_card fun s hs => ?_).trans Finset.card_biUnion_le
  obtain ⟨h2, p, hp, h3⟩ := Finset.mem_filter.mp hs
  refine Finset.mem_biUnion.mpr ⟨p - s, Finset.mem_erase.mpr ⟨fun h => hp (sub_eq_zero.mp h ▸ h2), ?_⟩,
    Finset.mem_filter.mpr ⟨h2, by rwa [add_sub_cancel]⟩⟩
  rw [h1.mem_toFinset]
  change triPoint ℓ (p - s) + 0 ∈ Metric.closedBall 0 r
  rw [add_zero, mem_closedBall_zero_iff, triPoint_sub', norm_sub_rev]
  exact h3

/-- A piece of the crystal in the container. -/
theorem hard_reference {ρ k ℓ : ℝ} (hρ : 0 < ρ) (hk : 0 < k) (hℓ : 0 < ℓ) (hρℓ : √3 / 2 * ℓ ^ 2 ≤ 1 / ρ) (r : ℝ) {t : ℝ}
    (ht : 0 < t) (ht1 : t < 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop, ∀ Λ : Set Plane, HardBox ρ k N Λ →
      ∃ (τ : Plane) (S : Finset Site), S.card = N ∧
        (∀ s ∈ S, Metric.closedBall (τ + triPoint (ℓ * (1 - t)) s) (ℓ / 4) ⊆ Λ) ∧ ((bdr ℓ r S).card : ℝ) ≤ K * √N := by
  classical
  obtain ⟨F, hF0, hF⟩ := bdr_exits hℓ r
  obtain ⟨a, ha⟩ : ∃ a, a = ℓ * (1 - t) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact mul_pos hℓ (by linarith)
  have hω : 0 < √3 / 2 * ℓ ^ 2 := by positivity
  set κ : ℝ := k / (√3 * a) with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨∑ v ∈ F, 1.155 * √(hexNat v) * (√(hexNat v) * κ + 2), Finset.sum_nonneg fun _ _ => by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, sqrt_small (ℓ * k) (show 0 < √3 / 2 * ℓ ^ 2 * t by positivity)] with N hN hNt Λ hΛ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs1 : 1 ≤ √N := Real.one_le_sqrt.mpr hN1
  have hv : volume Λ ≠ 0 := by rw [hΛ.area]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hint := interior_nonempty_of_volume hΛ.compact hΛ.convex hv
  obtain ⟨c, hw⟩ := hard_widths hΛ.compact hΛ.convex hv (by positivity) hΛ.perimeter
  set A := erode (2 * (ℓ / 4)) Λ with hA
  have hAsub : A ⊆ Λ := erode_sub hΛ.convex _
  have hAc : IsCompact A := hΛ.compact.of_isClosed_subset (erode_closed hΛ.compact.isClosed _) hAsub
  have hAv := vol_erode hΛ.compact hΛ.convex hw (fun _ => by positivity) (s := 2 * (ℓ / 4)) (by positivity)
  have hAt : volume A ≠ ∞ := hAc.measure_lt_top.ne
  have h1 : ENNReal.ofReal (N * (√3 / 2 * a ^ 2)) ≤ volume A := by
    rw [hΛ.area, ← ENNReal.ofReal_toReal hAt, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hAv
    refine (ENNReal.ofReal_le_iff_le_toReal hAt).mpr ?_
    have g1 : N * (√3 / 2 * ℓ ^ 2) ≤ N / ρ := by
      calc _ ≤ N * (1 / ρ) := mul_le_mul_of_nonneg_left hρℓ (Nat.cast_nonneg _)
        _ = N / ρ := by ring
    have g2 : √3 / 2 * a ^ 2 ≤ √3 / 2 * ℓ ^ 2 - √3 / 2 * ℓ ^ 2 * t := by
      have : (1 - t) ^ 2 ≤ 1 - t := by nlinarith
      calc √3 / 2 * a ^ 2 = √3 / 2 * ℓ ^ 2 * (1 - t) ^ 2 := by rw [ha]; ring
        _ ≤ √3 / 2 * ℓ ^ 2 * (1 - t) := mul_le_mul_of_nonneg_left this hω.le
        _ = _ := by ring
    have g3 := mul_le_mul_of_nonneg_left g2 (show (0 : ℝ) ≤ N by positivity)
    linarith
  obtain ⟨τ, hτ⟩ := exists_translate ha0 hAc hN h1
  have hfin := finite_lattice ha0 hAc.isBounded τ
  set P0 := hfin.toFinset with hP0
  have hPm : ∀ p, p ∈ P0 ↔ triPoint a p + τ ∈ A := fun p => by rw [hP0, hfin.mem_toFinset]; rfl
  have hPc : N ≤ P0.card := by rw [hP0, ← Set.ncard_eq_toFinset_card _ hfin]; exact hτ
  obtain ⟨S, hSP, hSN, hSL⟩ := exists_initial (latConvex_of_convex (erode_convex hΛ.convex _) τ hPm) hPc
  have hSA : ∀ s ∈ S, triPoint a s + τ ∈ A := fun s hs => (hPm s).mp (hSP hs)
  refine ⟨τ, S, hSN, fun s hs => ?_, ?_⟩
  · rw [← ha, add_comm]
    exact erode_ball hΛ.convex (by positivity) (hSA s hs)
  · have h2 : ∀ v ∈ F, ((S.filter fun p => p + v ∉ S).card : ℝ) ≤ 1.155 * √(hexNat v) * (√(hexNat v) * κ + 2) * √N := fun v hvF => by
      have hv0 : v ≠ 0 := fun h => hF0 (h ▸ hvF)
      have h3 : ∀ p ∈ S, ∀ q ∈ S, Local.dt v p - Local.dt v q ≤ (⌈√(hexNat v) * κ * √N⌉₊ : ℤ) := fun p hp q hq => by
        have h4 := dt_le hΛ.compact hΛ.convex hint (by positivity) hΛ.perimeter ha0 (hAsub (hSA p hp)) (hAsub (hSA q hq)) v
        have h5 : √(hexNat v) * (k * √N / (√3 * a)) = √(hexNat v) * κ * √N := by rw [hκ]; ring
        rw [h5] at h4
        have h6 := h4.trans (Nat.le_ceil _)
        exact_mod_cast h6
      refine (exits_card hSL hv0 h3).trans ?_
      have h7 := (Nat.ceil_lt_add_one (show 0 ≤ √(hexNat v) * κ * √N by positivity)).le
      rw [mul_assoc (1.155 * √(hexNat v))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    calc ((bdr ℓ r S).card : ℝ) ≤ ∑ v ∈ F, ((S.filter fun p => p + v ∉ S).card : ℝ) := by exact_mod_cast hF S
      _ ≤ ∑ v ∈ F, 1.155 * √(hexNat v) * (√(hexNat v) * κ + 2) * √N := Finset.sum_le_sum h2
      _ = _ := (Finset.sum_mul _ _ _).symm

section
variable {m n ℓ : ℝ} (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ)
include hn hm hℓ

/-- The energy of a piece of a crystal with another spacing. -/
lemma HF_crystal_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset Site) (c : Plane) (a : ℝ), ℓ / 2 ≤ a →
    HF m n (fun i : S => c + triPoint a i.1) ≤ S.card * Gen.latEnergy m n a + C * bdS n ℓ S := by
  obtain ⟨C, hC, h⟩ := V_ge_dcy hn hm
  refine ⟨C * 2 ^ n, by positivity, fun S c a ha => ?_⟩
  have ha0 : 0 < a := by linarith
  have hd : ∀ z : Site, dcy n (triPoint a z) ≤ 2 ^ n * dcy n (triPoint ℓ z) := fun z => by
    unfold dcy
    have h1 : (1 + ‖triPoint ℓ z‖) / 2 ≤ 1 + ‖triPoint a z‖ := by
      rw [Gen.triPoint_one_norm ℓ hℓ, Gen.triPoint_one_norm a ha0]
      have := mul_le_mul_of_nonneg_right ha (norm_nonneg (triPoint 1 z))
      linarith
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (show -n ≤ 0 by linarith)
    rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul] at h2
    linarith
  have h1 : ∀ i : S, ∑ j : S, Gen.V m n ‖triPoint a i.1 - triPoint a j.1‖ +
      ∑' p : {p : Site // p ∉ S}, Gen.V m n ‖triPoint a i.1 - triPoint a p.1‖ = siteSum m n a := fun i => by
    have hs := summable_V hn hm ha0 (triPoint a i.1)
    rw [tsum_notMem hs, add_sub_cancel]
    simp_rw [← triPoint_sub']
    rw [tsum_site_sub (fun z => Gen.V m n ‖triPoint a z‖) i.1]
    have h3 := summable_V hn hm ha0 0
    simp only [zero_sub, norm_neg] at h3
    rw [Local.tsum_split_zero h3, triPoint_zero', V_zero hn hm, zero_add]
    rfl
  have h2 : ∀ i : S, -(C * 2 ^ n * ∑' p : {p : Site // p ∉ S}, dcy n (triPoint ℓ i.1 - triPoint ℓ p.1)) ≤
      ∑' p : {p : Site // p ∉ S}, Gen.V m n ‖triPoint a i.1 - triPoint a p.1‖ := fun i => by
    rw [← tsum_mul_left, ← tsum_neg]
    refine Summable.tsum_le_tsum (fun p => ?_) ((((summable_dcy hℓ hn _).subtype _).mul_left (C * 2 ^ n)).neg)
      ((summable_V hn hm ha0 (triPoint a i.1)).subtype _)
    refine le_trans ?_ (h _)
    rw [← triPoint_sub', ← triPoint_sub', mul_assoc]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (hd _) hC)
  have h3 : HF m n (fun i : S => c + triPoint a i.1) = ∑ i : S, (1 / 2 * siteSum m n a -
      1 / 2 * ∑' p : {p : Site // p ∉ S}, Gen.V m n ‖triPoint a i.1 - triPoint a p.1‖) := by
    unfold HF
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [add_sub_add_left_eq_sub]
    rw [← h1 i]; ring
  rw [h3]
  have h4 : ∀ i : S, (1 / 2 * siteSum m n a - 1 / 2 * ∑' p : {p : Site // p ∉ S}, Gen.V m n ‖triPoint a i.1 - triPoint a p.1‖) ≤
      1 / 2 * siteSum m n a + C * 2 ^ n * ∑' p : {p : Site // p ∉ S}, dcy n (triPoint ℓ i.1 - triPoint ℓ p.1) := fun i => by
    have h5 : 0 ≤ C * 2 ^ n * ∑' p : {p : Site // p ∉ S}, dcy n (triPoint ℓ i.1 - triPoint ℓ p.1) :=
      mul_nonneg (by positivity) (tsum_nonneg fun _ => (dcy_pos _ _).le)
    linarith [h2 i]
  refine (Finset.sum_le_sum fun i _ => h4 i).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← Finset.mul_sum]
  rfl

lemma latEnergy_tendsto : Tendsto (fun t : ℝ => Gen.latEnergy m n (ℓ * (1 - t))) (𝓝[>] 0) (𝓝 (Gen.latEnergy m n ℓ)) := by
  have ha := Gen.spacing_pos hn hm
  have h1 : ContinuousAt (fun t : ℝ => 1 / 2 * (Gen.spacing m n ^ (-n) * Gen.Z n) * Gen.V m n (ℓ * (1 - t) / Gen.spacing m n)) 0 := by
    refine continuousAt_const.mul ?_
    have h2 : ContinuousAt (Gen.V m n) (ℓ * (1 - 0) / Gen.spacing m n) := by
      have h3 : ℓ * (1 - 0) / Gen.spacing m n ≠ 0 := by rw [sub_zero, mul_one]; positivity
      unfold Gen.V
      exact ((continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl h3))).sub
        (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl h3)))).div_const _
    exact ContinuousAt.comp (f := fun t : ℝ => ℓ * (1 - t) / Gen.spacing m n) h2 (by fun_prop)
  have h2 := h1.tendsto
  simp only [sub_zero, mul_one] at h2
  rw [← Gen.latEnergy_eq hn hm hℓ] at h2
  refine (h2.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact (Gen.latEnergy_eq hn hm (mul_pos hℓ (by linarith [ht.2]))).symm

/-- The lower bound for the partition function. -/
theorem le_hard_LZ (P : SPair m n ℓ) {ρ k : ℝ} (hρ : 0 < ρ) (hk : 0 < k) (hρℓ : √3 / 2 * ℓ ^ 2 ≤ 1 / ρ) {η : ℝ} (hη : 0 < η) :
    ∃ b₁ : ℝ, 1 ≤ b₁ ∧ ∀ b, b₁ ≤ b → ∀ᶠ N : ℕ in atTop, ∀ Λ : Set Plane, HardBox ρ k N Λ →
      -(η * N) ≤ LZ Λ (N := N) (Gen.energy m n) (N * Gen.latEnergy m n ℓ) (b ^ 60) + N * (60 * Real.log b) + N * thL m n ℓ := by
  classical
  obtain ⟨b₁, hb₁, h⟩ := free_lower P hn hm hℓ (show 0 < η / 4 by positivity)
  have e1 : 0 < 8 / ℓ := by positivity
  refine ⟨b₁ + 8 / ℓ, by linarith, fun b hb => ?_⟩
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  obtain ⟨C, r, ε, hC, hr, hε, h1⟩ := h b (by linarith)
  obtain ⟨W, hW⟩ : ∃ W, W = b ^ 60 := ⟨_, rfl⟩
  have hW0 : 0 < W := by rw [hW]; exact pow_pos hb0 60
  have hω : (b ^ 23)⁻¹ ≤ ℓ / 8 := by
    have h2 : 8 / ℓ ≤ b ^ 23 := by
      have : b ≤ b ^ 23 := le_self_pow₀ hb1 (by norm_num)
      linarith
    calc (b ^ 23)⁻¹ ≤ (8 / ℓ)⁻¹ := inv_anti₀ e1 h2
      _ = ℓ / 8 := inv_div _ _
  -- the spacing
  obtain ⟨t, ht0, ht1, ht2, ht3⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 / 4 ∧ ℓ * t < ε ∧
      Gen.latEnergy m n (ℓ * (1 - t)) < Gen.latEnergy m n ℓ + η / (4 * W) := by
    have g1 := (latEnergy_tendsto hn hm hℓ).eventually (gt_mem_nhds (show Gen.latEnergy m n ℓ < Gen.latEnergy m n ℓ + η / (4 * W) by
      have : 0 < η / (4 * W) := by positivity
      linarith))
    have g2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 (min (1 / 4) (ε / ℓ)) := Ioo_mem_nhdsGT (by positivity)
    obtain ⟨t, h2, h3⟩ := (g1.and g2).exists
    refine ⟨t, h3.1, h3.2.trans_le (min_le_left _ _), ?_, h2⟩
    have := h3.2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hℓ] at this; linarith
  obtain ⟨a, ha⟩ : ∃ a, a = ℓ * (1 - t) := ⟨_, rfl⟩
  have ha0 : ℓ / 2 ≤ a := by rw [ha]; nlinarith
  have hap : 0 < a := by linarith
  have haε : |a - ℓ| < ε := by
    have : a - ℓ = -(ℓ * t) := by rw [ha]; ring
    rw [this, abs_neg, abs_of_pos (by positivity)]; exact ht2
  obtain ⟨C₁, hC₁, h2⟩ := HF_crystal_le hn hm hℓ
  obtain ⟨C₂, r₂, hC₂, hr₂, h3⟩ := bdS_le hn hℓ (ε := η / (4 * W * (C₁ + 1))) (by positivity)
  obtain ⟨K, hK, h4⟩ := hard_reference hρ hk hℓ hρℓ (max r r₂) ht0 (by linarith)
  filter_upwards [eventually_ge_atTop 1, h4, sqrt_small ((C + W * C₁ * C₂) * K) (show 0 < η / 4 by positivity)]
    with N hN h5 h6 Λ hΛ
  obtain ⟨τ, S, hSN, hSΛ, hSb⟩ := h5 Λ hΛ
  rw [← ha] at hSΛ
  have hE := hard_ens hn hm hρ hN hΛ (N * Gen.latEnergy m n ℓ)
  have h7 := h1 S τ a haε
  -- the energy of the reference configuration
  set E₀ := HF m n (fun i : S => τ + triPoint a i.1) with hE₀
  have c1 : (bdr ℓ r S).card ≤ ((bdr ℓ (max r r₂) S).card : ℝ) := by exact_mod_cast bdr_mono ℓ (le_max_left _ _) S
  have c2 : (bdr ℓ r₂ S).card ≤ ((bdr ℓ (max r r₂) S).card : ℝ) := by exact_mod_cast bdr_mono ℓ (le_max_right _ _) S
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h8 : W * (E₀ - N * Gen.latEnergy m n ℓ) ≤ η / 4 * N + η / 4 * N + W * C₁ * C₂ * (K * √N) := by
    have g1 := h2 S τ a ha0
    have g2 := mul_le_mul_of_nonneg_left (h3 S) hC₁
    rw [hSN] at g1 g2
    have g3 : N * Gen.latEnergy m n a ≤ N * (Gen.latEnergy m n ℓ + η / (4 * W)) :=
      mul_le_mul_of_nonneg_left (by rw [ha]; exact ht3.le) hN0
    have g4 : C₁ * (C₂ * (bdr ℓ r₂ S).card) ≤ C₁ * (C₂ * (K * √N)) := by
      have := c2.trans hSb
      gcongr
    have g5 : E₀ - N * Gen.latEnergy m n ℓ ≤ N * (η / (4 * W)) + C₁ * (η / (4 * W * (C₁ + 1)) * N) + C₁ * (C₂ * (K * √N)) := by
      linarith
    have g6 : W * (C₁ * (η / (4 * W * (C₁ + 1)) * N)) ≤ η / 4 * N := by
      have e : W * (C₁ * (η / (4 * W * (C₁ + 1)) * N)) = η / 4 * N * (C₁ / (C₁ + 1)) := by field_simp
      rw [e]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
    have g7 : W * (N * (η / (4 * W))) = η / 4 * N := by field_simp
    have g8 := mul_le_mul_of_nonneg_left g5 hW0.le
    linarith
  -- the discs in the container
  have h9 := cell_lower (D := Dr ((b ^ 23)⁻¹)) (Λ := Λ) (measurableSet_Dr _) (y := fun i : S => τ + triPoint a i.1) (fun i u hu =>
      hSΛ i.1 i.2 (mem_closedBall_iff_norm.mpr (by rw [add_sub_cancel_left]; exact (mem_Dr.mp hu).trans (hω.trans (by linarith)))))
    (fun i j hij u hu v hv he => by
      have h3 : triPoint a (i.1 - j.1) = v - u := by
        rw [triPoint_sub']
        have : τ + triPoint a i.1 + u = τ + triPoint a j.1 + v := he
        rw [add_assoc, add_assoc] at this
        rw [sub_eq_sub_iff_add_eq_add, add_left_cancel this, add_comm]
      have h4 := norm_triPoint_pos hap (sub_ne_zero.mpr fun h => hij (Subtype.ext h))
      rw [h3] at h4
      have h5 := (norm_sub_le v u).trans (add_le_add (mem_Dr.mp hv) (mem_Dr.mp hu))
      linarith)
    (g := fun x : S → Plane => ENNReal.ofReal (Real.exp (-b ^ 60 * (HF m n x - N * Gen.latEnergy m n ℓ))))
    fun σ x => by rw [HF_comp]
  have hcard : Fintype.card S = Fintype.card (Fin N) := by rw [Fintype.card_coe, Fintype.card_fin, hSN]
  have h10 := lint_equiv (Fintype.equivOfCardEq hcard) Λ
    (fun x : Fin N → Plane => ENNReal.ofReal (Real.exp (-b ^ 60 * (HF m n x - N * Gen.latEnergy m n ℓ))))
  simp only [HF_comp] at h10
  rw [← h10, Fintype.card_coe, hSN] at h9
  -- change of the reference energy
  have h11 : ENNReal.ofReal (Real.exp (-(W * (E₀ - N * Gen.latEnergy m n ℓ)))) *
      ENNReal.ofReal (Real.exp (-(S.card * (60 * Real.log b + (thL m n ℓ + η / 4))) - C * (bdr ℓ r S).card)) ≤
        ∫⁻ u in {u : S → Plane | ∀ i, u i ∈ Dr ((b ^ 23)⁻¹)}, ENNReal.ofReal (Real.exp (-b ^ 60 *
          (HF m n ((fun i : S => τ + triPoint a i.1) + u) - N * Gen.latEnergy m n ℓ))) := by
    refine (mul_le_mul_right h7 _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun u => le_of_eq ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    have : HF m n ((fun i : S => τ + triPoint a i.1) + u) = HF m n (fun i : S => τ + triPoint a i.1 + u i) := rfl
    rw [this, hW]; ring
  have h12 := hE.le_LZ (pow_pos hb0 60).le
    (B := -(W * (E₀ - N * Gen.latEnergy m n ℓ)) + (-(S.card * (60 * Real.log b + (thL m n ℓ + η / 4))) - C * (bdr ℓ r S).card)) (by
      rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine h11.trans ?_
      rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast N.factorial_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
      refine h9.trans (le_of_eq ?_)
      simp only [HF_energy hn hm]; rfl)
  rw [hSN] at h12
  have h13 : C * (bdr ℓ r S).card ≤ C * (K * √N) := mul_le_mul_of_nonneg_left (c1.trans hSb) hC
  linarith

end

/-- Both bounds. -/
theorem hard_abs {m n ρ k : ℝ} (hn : 2 < n) (hm : n < m) (hρ : 0 < ρ) (hk : 0 < k) {η : ℝ} (hη : 0 < η) : ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β, β₀ ≤ β → ∀ᶠ N : ℕ in atTop, ∀ Λ : Set Plane, HardBox ρ k N Λ →
      |LZ Λ (N := N) (Gen.energy m n) (N * Gen.latEnergy m n (wallSpacing m n ρ)) β + N * Real.log β +
        N * harmConst m n (wallSpacing m n ρ)| ≤ η * N := by
  have ha := Gen.spacing_pos hn hm
  obtain ⟨ℓ, hℓd⟩ : ∃ ℓ, ℓ = wallSpacing m n ρ := ⟨_, rfl⟩
  have h3 : 0 < √3 := by positivity
  have hsq : √(2 / (√3 * ρ)) ^ 2 = 2 / (√3 * ρ) := Real.sq_sqrt (by positivity)
  have hℓ : 0 < ℓ := by rw [hℓd]; exact lt_min ha (Real.sqrt_pos.mpr (by positivity))
  have hℓa : ℓ ≤ Gen.spacing m n := by rw [hℓd]; exact min_le_left _ _
  have hρℓ : √3 / 2 * ℓ ^ 2 ≤ 1 / ρ := by
    have h1 : ℓ ^ 2 ≤ 2 / (√3 * ρ) := by
      rw [← hsq]; exact pow_le_pow_left₀ hℓ.le (by rw [hℓd]; exact min_le_right _ _) 2
    calc _ ≤ √3 / 2 * (2 / (√3 * ρ)) := by gcongr
      _ = _ := by field_simp
  obtain ⟨P, c₀, hc₀, hP⟩ : ∃ (P : SPair m n ℓ) (c₀ : ℝ), 0 < c₀ ∧ Compl P c₀ ρ k := by
    rcases min_choice (Gen.spacing m n) (√(2 / (√3 * ρ))) with h | h
    · exact compl_low hn hm hℓ (hℓd.trans h) ρ k
    · refine compl_high hn hm hℓ hℓa hρ hk ?_
      have : ℓ = √(2 / (√3 * ρ)) := hℓd.trans h
      rw [this, hsq]; field_simp
  obtain ⟨b₁, hb₁, h1⟩ := hard_LZ_le hn hm hℓ hc₀ hρ hk hP hη
  obtain ⟨b₂, hb₂, h2⟩ := le_hard_LZ hn hm hℓ P hρ hk hρℓ hη
  have hmax : 1 ≤ max b₁ b₂ := hb₁.trans (le_max_left _ _)
  refine ⟨max b₁ b₂ ^ 60, by positivity, fun β hβ => ?_⟩
  obtain ⟨b, hb, rfl, hlog⟩ := exists_b60 hmax hβ
  filter_upwards [h1 b ((le_max_left _ _).trans hb), h2 b ((le_max_right _ _).trans hb)] with N h3 h4 Λ hΛ
  have h5 := h3 Λ hΛ
  have h6 := h4 Λ hΛ
  have e : harmConst m n ℓ = thL m n ℓ := by rw [harmConst_eq hn hm hℓ]; unfold thL; ring
  rw [hlog] at h5 h6
  rw [← hℓd, e, abs_le]
  constructor <;> linarith

/-- **Theorem 1.3.** -/
theorem hardWallEquipartition : HardWallEquipartition := fun m n ρ k hn hm hρ hk Λ hΛ => by
  have hE : ∀ᶠ N : ℕ in atTop, ∀ A ∈ ({A | HardBox ρ k N A} : Set (Set Plane)),
      Ens A (N := N) (Gen.energy m n) (N * Gen.latEnergy m n (wallSpacing m n ρ)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN A hA
    exact hard_ens hn hm hρ hN hA _
  -- the container for `N = 0` is not used
  let Λ' : ℝ → ℕ → Set Plane := fun _ N => Λ N
  have h0 : HardBox ρ k 0 (∅ : Set Plane) := ⟨isCompact_empty, convex_empty, by simp, by simp⟩
  have h := asymp (N := fun N => N) (Λ := fun _ N => if N = 0 then ∅ else Λ N) (U := fun N => (Gen.energy m n : (Fin N → Plane) → ℝ))
    (c := fun N => N * Gen.latEnergy m n (wallSpacing m n ρ)) (θ := harmConst m n (wallSpacing m n ρ))
    (L := fun N => {A | HardBox ρ k N A}) (fun _ N => by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · exact h0
      · rw [ite_eq_right hN.ne']; exact hΛ N hN)
    (eventually_gt_atTop 0) hE (fun η hη => hard_abs hn hm hρ hk hη)
  constructor
  · intro ε hε
    obtain ⟨β₀, hβ₀⟩ := h.1 ε hε
    refine ⟨β₀, fun β hβ => ?_⟩
    filter_upwards [hβ₀ β hβ, eventually_gt_atTop 0] with N hN hN0
    rwa [ite_eq_right hN0.ne'] at hN
  · intro ε hε
    obtain ⟨β₀, hβ₀⟩ := h.2 ε hε
    refine ⟨max β₀ 1, fun β hβ => ?_⟩
    have hb : 0 < β := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hβ)
    filter_upwards [hβ₀ β ((le_max_left _ _).trans hβ), eventually_gt_atTop 0] with N hN hN0
    rw [ite_eq_right hN0.ne'] at hN
    rwa [(hard_ens hn hm hρ hN0 (hΛ N hN0) _).mean_sub hb] at hN

end LJ.Low