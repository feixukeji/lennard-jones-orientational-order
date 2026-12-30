import LJLow.Energy
import LJLow.Pack

/-!
# The Gaussian integral of a lattice frame

For a frame in a square, the integral of `e^{-t T/2}` over the small displacements of its sites is at most
`((2π/β) e^{ε - L/2})^a`, where `a` is the number of inner sites and `L` is the mean of the logarithm of the
determinants.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal

namespace LJ.Low

open LJ
open LJ.Local (lat)

/-! ### Changes of variables -/

/-- Integration of a function of some of the coordinates. -/
lemma lint_sub {κ ι : Type} [Fintype κ] [Fintype ι] (σ : κ ↪ ι) {D : Set Plane} (hD : MeasurableSet D)
    (hDf : volume D ≠ ⊤) {H : (κ → Plane) → ℝ≥0∞} (hH : ∀ y, H y ≠ ⊤) :
    ∫⁻ x in {x : ι → Plane | ∀ i, x i ∈ D}, H (fun v => x (σ v)) ≤
      (∫⁻ y, H y) * volume D ^ (Fintype.card ι - Fintype.card κ) := by
  classical
  set s : Finset ι := Finset.univ.map σ with hs
  have hmem : ∀ v, σ v ∈ s := fun v => Finset.mem_map_of_mem _ (Finset.mem_univ v)
  set e : κ ≃ s := Equiv.ofBijective (fun v => ⟨σ v, hmem v⟩) ⟨fun v w h => σ.injective (congrArg Subtype.val h),
    fun a => by
      obtain ⟨v, -, hv⟩ := Finset.mem_map.mp a.2
      exact ⟨v, Subtype.ext hv⟩⟩ with he
  set B : Set ({i // i ∉ s} → Plane) := {z | ∀ i, z i ∈ D} with hB
  have hBm : MeasurableSet B := measurableSet_pi hD
  have hc : Fintype.card {i // i ∉ s} = Fintype.card ι - Fintype.card κ := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hs, Finset.card_map, Finset.card_univ]
  have hBv : volume B = volume D ^ (Fintype.card ι - Fintype.card κ) := by rw [hB, volume_pi_const, hc]
  have h1 := lintegral_split s (fun z => H fun v => z (e v)) (fun _ => 1) (A := univ) (B := B)
    MeasurableSet.univ hBm (fun z => hH _) (by
      rw [setLIntegral_const, one_mul, hBv]; exact ENNReal.pow_ne_top hDf)
  rw [setLIntegral_const, one_mul, hBv, Measure.restrict_univ] at h1
  have h2 : ∫⁻ z : s → Plane, H (fun v => z (e v)) = ∫⁻ y, H y := by
    have h := volume_measurePreserving_piCongrLeft (fun _ : s => Plane) e
    rw [← h.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    refine lintegral_congr fun y => congrArg H (funext fun v => ?_)
    exact Equiv.piCongrLeft_apply_apply (P := fun _ : s => Plane) e y v
  rw [h2] at h1
  have h3 : {x : ι → Plane | ∀ i, x i ∈ D} ⊆
      {x : ι → Plane | (fun i : s => x i) ∈ univ ∧ (fun i : {i // i ∉ s} => x i) ∈ B} :=
    fun x hx => ⟨mem_univ _, fun i => hx i⟩
  refine ((lintegral_mono_set h3).trans (le_of_eq ?_)).trans h1
  exact lintegral_congr fun x => (mul_one _).symm

/-- Displacements in the coordinates of a frame. -/
lemma lint_frame {κ : Type} [Fintype κ] (O : Plane ≃ₗᵢ[ℝ] Plane) (c : κ → Plane) {H : (κ → Plane) → ℝ≥0∞}
    (hH : Measurable H) : ∫⁻ y : κ → Plane, H (fun v => O.symm (y v - c v)) = ∫⁻ η, H η := by
  have h : MeasurePreserving fun (y : κ → Plane) v => O.symm (y v - c v) :=
    volume_preserving_pi (f := fun v (x : Plane) => O.symm (x - c v)) fun v =>
      O.symm.measurePreserving.comp (measurePreserving_sub_right volume (c v))
  exact h.lintegral_comp hH

lemma volume_ball_le_one {r : ℝ} (hr : r ≤ 1 / 4) : volume (Metric.closedBall (0 : Plane) r) ≤ 1 := by
  have h : Metric.closedBall (0 : Plane) r ⊆ Sq !₂[-1 / 2, -1 / 2] 1 := fun x hx i => by
    have h1 := (Ker.abs_coord_le x i).trans ((mem_closedBall_zero_iff.mp hx).trans hr)
    rw [abs_le] at h1
    fin_cases i <;> constructor <;> simp at h1 ⊢ <;> linarith [h1.1, h1.2]
  refine (measure_mono h).trans (le_of_eq ?_)
  rw [volume_Sq _ zero_le_one]; simp

/-! ### The integral -/

/-- Evaluation of the Gaussian bound. -/
lemma gauss_eval {t B L ε D δ : ℝ} {a : ℕ} (hB : 0 < B) (hδ : 0 < δ) (hD : 0 < D) (ht : B * δ ≤ t)
    (hδε : Real.exp (-ε) ≤ δ * δ) (hL : a * L ≤ Real.log D) :
    Real.sqrt (2 * Real.pi / t) ^ (2 * a) / Real.sqrt (δ ^ (a * 2) * D) ≤
      (2 * Real.pi / B * Real.exp (ε - L / 2)) ^ a := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hpi := Real.pi_pos
  rw [pow_mul, Real.sq_sqrt (by positivity), Real.sqrt_mul (by positivity), pow_mul, pow_two,
    Real.sqrt_mul_self (by positivity)]
  have h1 : Real.exp (L / 2) ^ a ≤ Real.sqrt D := by
    rw [← Real.exp_nat_mul]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Real.exp_nat_mul, ← Real.le_log_iff_exp_le hD]
    push_cast; linarith
  have h2 : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  rw [div_le_iff₀ (by positivity)]
  calc (2 * Real.pi / t) ^ a ≤ (2 * Real.pi / B * Real.exp (ε - L / 2) * (δ * Real.exp (L / 2))) ^ a := by
        refine pow_le_pow_left₀ (by positivity) ?_ a
        have e : 2 * Real.pi / B * Real.exp (ε - L / 2) * (δ * Real.exp (L / 2)) =
            2 * Real.pi / B * (δ * Real.exp ε) := by
          have : Real.exp (ε - L / 2) * Real.exp (L / 2) = Real.exp ε := by rw [← Real.exp_add]; ring_nf
          linear_combination 2 * Real.pi / B * δ * this
        rw [e]
        have h3 : 1 ≤ δ * δ * Real.exp ε := by
          have := mul_le_mul_of_nonneg_right hδε (Real.exp_pos ε).le
          rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
        rw [div_le_iff₀ ht0]
        have h4 : 2 * Real.pi / B * (δ * Real.exp ε) * (B * δ) = 2 * Real.pi * (δ * δ * Real.exp ε) := by
          field_simp
        have h5 : 2 * Real.pi / B * (δ * Real.exp ε) * (B * δ) ≤ 2 * Real.pi / B * (δ * Real.exp ε) * t :=
          mul_le_mul_of_nonneg_left ht (by positivity)
        have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * Real.pi)
        linarith
    _ = (2 * Real.pi / B * Real.exp (ε - L / 2)) ^ a * (δ ^ a * Real.exp (L / 2) ^ a) := by
        rw [mul_pow, mul_pow δ]
    _ ≤ _ := by gcongr

namespace SPair

variable {m n ℓ : ℝ} (S : SPair m n ℓ)

theorem frame_int (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) {G : Ker} (hr : G.Rapid) {J c L ε : ℝ} (hc : 0 < c)
    (hε : 0 < ε)
    (h1 : ∀ A : Finset Site, (tm (S.MJ G J) A).PosDef ∧ A.card * L ≤ Real.log (tm (S.MJ G J) A).det)
    (h2 : ∀ (A : Finset Site) (K : ℕ), (∀ v ∈ A, v + ((K : ℤ), 0) ∉ A) → ∀ u : A × Fin 2 → ℝ,
      c * (u ⬝ᵥ u) ≤ (K : ℝ) ^ 2 * (u ⬝ᵥ tm (S.MJ G J) A *ᵥ u)) :
    ∃ b₁ : ℝ, 1 ≤ b₁ ∧ ∀ b, b₁ ≤ b → ∀ (q p g : Plane) (O : Plane ≃ₗᵢ[ℝ] Plane), ‖g‖ = ℓ →
      (∀ v, lat g v = O (triPoint ℓ v)) → ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {z : κ → Site},
      Function.Injective z → ∀ (s : κ → Prop) [DecidablePred s],
      (∀ v, s v → p + lat g (z v) ∈ Sqi q (b ^ 2) (10 * b)) →
      (∀ u, p + lat g u ∈ Sqi q (b ^ 2) (7 * b) → ∃ v, z v = u) →
      ∫⁻ η in {η : κ → Plane | ∀ v, η v ∈ Metric.closedBall (0 : Plane) (2 * (b ^ 23)⁻¹)},
        ENNReal.ofReal (Real.exp (-((b ^ 60 - 3 * b ^ 30) / 2) *
          (co η ⬝ᵥ S.TM G J z (dom q p O b) *ᵥ co η))) ≤
        ENNReal.ofReal ((2 * Real.pi / b ^ 60 * Real.exp (ε - L / 2)) ^ Fintype.card {v // s v}) := by
  obtain ⟨C, hC, hT⟩ := S.TM_lower hn hm hℓ hr
  set C' := C * (Real.sqrt 3 / 2 * ℓ ^ 2)⁻¹ * ((2 / ℓ + 2) ^ 2 / c) with hC'
  have hC'0 : 0 ≤ C' := by positivity
  refine ⟨max (max 8 C') (max (J / 3) (max (ℓ / 5) (2 * (1 + ε) / ε))), ?_, ?_⟩
  · exact (by norm_num : (1 : ℝ) ≤ 8).trans ((le_max_left _ _).trans (le_max_left _ _))
  intro b hb q p g O hg hO κ _ _ z hz s _ hs hcov
  have hb8 : 8 ≤ b := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
  have hbC : C' ≤ b := ((le_max_right _ _).trans (le_max_left _ _)).trans hb
  have hbJ : J / 3 ≤ b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hbℓ : ℓ / 5 ≤ b := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hb
  have hbε : 2 * (1 + ε) / ε ≤ b := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hb
  have hb0 : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  set a := Fintype.card {v // s v} with ha
  set z' : {v // s v} → Site := fun v => z v.1 with hz'
  have hzi' : Function.Injective z' := fun v w h => Subtype.ext (hz h)
  -- the number of inner sites
  have hcard : (a : ℝ) * (Real.sqrt 3 / 2 * ℓ ^ 2) ≤ b ^ 4 := by
    have h3 := card_sites_le (A := Finset.univ.image z') hℓ (M := b ^ 2) (r := 10 * b) (q := q) (p := p)
      (by linarith) (by positivity) hg fun v hv => by
        obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hv
        exact hs w.1 w.2
    rw [Finset.card_image_of_injective _ hzi', Finset.card_univ] at h3
    refine h3.trans (le_of_eq (by ring))
  -- the width
  obtain ⟨p1, p2, p3⟩ := tmz_transfer hzi' h1 h2
  set K : ℕ := ⌈2 * b ^ 2 / ℓ⌉₊ + 1 with hK
  have hKl : 2 * b ^ 2 / ℓ < K := by
    rw [hK]; push_cast
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  have hKu : (K : ℝ) ≤ (2 / ℓ + 2) * b ^ 2 := by
    rw [hK]; push_cast
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * b ^ 2 / ℓ)).le
    have h3 : 1 ≤ b ^ 2 := one_le_pow₀ hb1
    calc _ ≤ 2 * b ^ 2 / ℓ + 1 + 1 := by linarith
      _ ≤ 2 * b ^ 2 / ℓ + 2 * b ^ 2 := by linarith
      _ = _ := by ring
  have hwidth : ∀ v w, z' w ≠ z' v + ((K : ℤ), 0) := fun v w h => by
    have h3 := norm_sub_le_Sqi (by positivity) (hs w.1 w.2) (hs v.1 v.2)
    have h4 : z w.1 = z v.1 + ((K : ℤ), 0) := h
    rw [h4, lat_add, ← add_assoc, add_sub_cancel_left] at h3
    have h5 : lat g ((K : ℤ), 0) = (K : ℝ) • g := by unfold LJ.Local.lat; simp
    rw [h5, norm_smul, hg, Real.norm_of_nonneg (Nat.cast_nonneg _)] at h3
    rw [div_lt_iff₀ hℓ] at hKl
    linarith
  have hlow := p3 K hwidth
  -- the form on the inner sites
  set δ := 1 - b⁻¹ with hδ
  have hbinv : b⁻¹ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) hb8
  have hbinv0 : 0 < b⁻¹ := by positivity
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hDm : MeasurableSet (dom q p O b) := measurableSet_dom q p O b
  have hle : ∀ u : {v // s v} × Fin 2 → ℝ, u ⬝ᵥ (δ • tmz (S.MJ G J) z') *ᵥ u ≤
      ex s u ⬝ᵥ S.TM G J z (dom q p O b) *ᵥ ex s u := fun u => by
    have h3 := hT J hz s hDm hb0.le (fun v hv d hd => by
        refine hcov _ ?_
        have hdJ : ‖triPoint ℓ d‖ ≤ J := by
          by_contra hlt
          exact hd (by unfold QJ; rw [ite_eq_right hlt])
        have h4 := Sqi_near (hs v hv) (y := p + lat g (z v - d)) (t := J) (by
          rw [add_sub_add_left_eq_sub, LJ.Local.lat_sub, sub_sub_cancel_left, norm_neg, hO, O.norm_map]
          exact hdJ)
        exact Sqi_mono (by linarith) h4) (fun x hx v hv => by
        by_contra hlt
        refine hx ?_
        change p + O x ∈ Sqi q (b ^ 2) (9 * b)
        have h4 := Sqi_near (hs v hv) (y := p + O x) (t := b) (by
          rw [add_sub_add_left_eq_sub, hO, ← map_sub, O.norm_map]; exact (not_le.mp hlt).le)
        rwa [show 10 * b - b = 9 * b by ring] at h4) u
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h4 := hlow u
    set Q := u ⬝ᵥ tmz (S.MJ G J) z' *ᵥ u with hQ
    have hQ0 : 0 ≤ Q := by
      have h5 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      have hK0 : (0 : ℝ) < K := lt_of_le_of_lt (by positivity) hKl
      by_contra hneg
      have : (K : ℝ) ^ 2 * Q < 0 := mul_neg_of_pos_of_neg (by positivity) (not_le.mp hneg)
      have h6 : 0 ≤ c * (u ⬝ᵥ u) := by positivity
      linarith
    have hu0 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h5 : C * ((1 + b) ^ 60)⁻¹ * a * (u ⬝ᵥ u) ≤ b⁻¹ * Q := by
      have k1 : (u ⬝ᵥ u) ≤ ((2 / ℓ + 2) ^ 2 / c) * b ^ 4 * Q := by
        have k2 : (K : ℝ) ^ 2 ≤ (2 / ℓ + 2) ^ 2 * b ^ 4 := by
          calc (K : ℝ) ^ 2 ≤ ((2 / ℓ + 2) * b ^ 2) ^ 2 := by gcongr
            _ = _ := by ring
        have k3 := h4.trans (mul_le_mul_of_nonneg_right k2 hQ0)
        rw [mul_comm, ← le_div_iff₀ hc] at k3
        exact k3.trans (le_of_eq (by ring))
      have k2 : (a : ℝ) ≤ (Real.sqrt 3 / 2 * ℓ ^ 2)⁻¹ * b ^ 4 := by
        rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]; exact hcard
      have k3 : ((1 + b) ^ 60)⁻¹ ≤ (b ^ 60)⁻¹ := inv_anti₀ (by positivity) (by gcongr; linarith)
      calc C * ((1 + b) ^ 60)⁻¹ * a * (u ⬝ᵥ u) ≤
            C * (b ^ 60)⁻¹ * ((Real.sqrt 3 / 2 * ℓ ^ 2)⁻¹ * b ^ 4) * (((2 / ℓ + 2) ^ 2 / c) * b ^ 4 * Q) := by gcongr
        _ = C' * ((b ^ 60)⁻¹ * b ^ 8) * Q := by rw [hC']; ring
        _ ≤ b * ((b ^ 60)⁻¹ * b ^ 58) * Q := by
            gcongr
            · norm_num
        _ = b⁻¹ * Q := by
            have : (b ^ 60)⁻¹ * b ^ 58 = b⁻¹ * b⁻¹ := by
              rw [show b ^ 60 = b ^ 58 * b * b by ring, mul_inv, mul_inv]
              have : (b ^ 58)⁻¹ * b ^ 58 = 1 := inv_mul_cancel₀ (by positivity)
              linear_combination b⁻¹ * b⁻¹ * this
            rw [this, ← mul_assoc, mul_inv_cancel₀ hb0.ne', one_mul]
    rw [hδ, sub_mul, one_mul]
    linarith
  have hP0 : (δ • tmz (S.MJ G J) z').PosDef := p1.smul hδ0
  -- the parameter
  have hb30 : 1 ≤ b ^ 29 := one_le_pow₀ hb1
  have ht1 : b ^ 60 * δ ≤ b ^ 60 - 3 * b ^ 30 := by
    have e : b ^ 60 * δ = b ^ 60 - b ^ 59 := by
      rw [hδ, mul_sub, mul_one, show b ^ 60 = b ^ 59 * b by ring, mul_assoc, mul_inv_cancel₀ hb0.ne', mul_one]
    rw [e, show b ^ 59 = b ^ 30 * b ^ 29 by ring]
    have : 3 ≤ b ^ 29 := by
      calc (3 : ℝ) ≤ b := by linarith
        _ ≤ b ^ 29 := le_self_pow₀ hb1 (by norm_num)
    have h30 : 0 < b ^ 30 := by positivity
    nlinarith
  have ht0 : 0 < b ^ 60 - 3 * b ^ 30 := lt_of_lt_of_le (by positivity) ht1
  have h3 := gauss_box s (S.TM_symm G J z (dom q p O b)) (S.TM_nonneg hn hm hℓ hr J hz (dom q p O b)) hP0 hle ht0
    (D := Metric.closedBall (0 : Plane) (2 * (b ^ 23)⁻¹)) Metric.isClosed_closedBall.measurableSet
    (volume_ball_le_one (by
      have : (b ^ 23)⁻¹ ≤ b⁻¹ := inv_anti₀ hb0 (le_self_pow₀ hb1 (by norm_num))
      linarith))
  refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [det_smul, Fintype.card_prod, Fintype.card_fin]
  refine gauss_eval (by positivity) hδ0 p1.det_pos ht1 ?_ p2
  have hx : ε / (1 + ε) ≥ 2 * b⁻¹ := by
    have h4 := inv_anti₀ (by positivity) hbε
    rw [inv_div] at h4
    have : 2 * (ε / (2 * (1 + ε))) = ε / (1 + ε) := by field_simp
    linarith
  have h5 : Real.exp (-ε) ≤ 1 - ε / (1 + ε) := by
    have e : 1 - ε / (1 + ε) = (1 + ε)⁻¹ := by field_simp; ring
    rw [e, Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp ε])
  have h6 : 1 - 2 * b⁻¹ ≤ δ * δ := by rw [hδ]; nlinarith
  linarith

end SPair

end LJ.Low
