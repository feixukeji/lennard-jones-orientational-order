import LJLocal.CanonFrozen
import LJLocal.HardLat
import LJLocal.HardGeom
import LJLocal.StatementHard

/-!
# Theorem 1.6 (b): hard walls
-/

open MeasureTheory Set
open scoped Real ENNReal

namespace LJ.Local

open LJ
open OAI.SharpPlanar (hexNat)

variable {Λ : Set Plane}

/-! ### Widths of the container -/

lemma hard_widths (hc : IsCompact Λ) (hconv : Convex ℝ Λ) (hv : volume Λ ≠ 0) {P : ℝ}
    (hP0 : 0 ≤ P) (hP : μH[1] (frontier Λ) ≤ ENNReal.ofReal P) :
    ∃ c, Widths Λ c fun _ => P / 2 := by
  have hint := interior_nonempty_of_volume hc hconv hv
  have hne : Λ.Nonempty := hint.mono interior_subset
  have hcont : ∀ i : Fin 2, Continuous fun z : Plane => z i := fun i => PiLp.continuous_apply 2 _ i
  have hex : ∀ i : Fin 2, ∃ p ∈ Λ, ∀ z ∈ Λ, p i ≤ z i := by
    intro i
    obtain ⟨p, hp, h⟩ := hc.exists_isMinOn hne (hcont i).continuousOn
    exact ⟨p, hp, fun z hz => h hz⟩
  choose p hp hmin using hex
  refine ⟨fun i => p i i, fun z hz i => ⟨hmin i z hz, ?_⟩⟩
  fin_cases i
  · have := width_le hc hconv hint hP0 hP (α := 1) (β := 0) (by norm_num) (hp 0) hz
    simp only [Fin.zero_eta]
    linarith
  · have := width_le hc hconv hint hP0 hP (α := 0) (β := 1) (by norm_num) (hp 1) hz
    simp only [Fin.mk_one]
    linarith

lemma vol_le_widths (hc : IsCompact Λ) {c w : Fin 2 → ℝ} (hw : Widths Λ c w) (hw0 : 0 ≤ w 0) :
    volume Λ ≤ ENNReal.ofReal (w 0 * w 1) := by
  rw [vol_slices 0 hc.isClosed.measurableSet]
  have h1 : ∀ y, volume {x | pt 0 x y ∈ Λ} ≤
      (Icc (c 1) (c 1 + w 1)).indicator (fun _ => ENNReal.ofReal (w 0)) y := by
    intro y
    have e : ∀ x, pt 0 x y 0 = x ∧ pt 0 x y 1 = y := fun x => by simp [pt]
    by_cases hy : y ∈ Icc (c 1) (c 1 + w 1)
    · rw [indicator_of_mem hy]
      refine vol_le_of_dist (fun x hx x' hx' _ => ?_) hw0
      have h1 := (hw _ hx 0).1
      have h2 := (hw _ hx' 0).2
      rw [(e _).1] at h1 h2
      linarith
    · rw [indicator_of_notMem hy]
      refine le_of_eq (measure_mono_null (fun x hx => hy ?_) measure_empty)
      have h1 := hw _ hx 1
      rwa [(e _).2] at h1
  refine (lintegral_mono h1).trans (le_of_eq ?_)
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    ← ENNReal.ofReal_mul hw0, add_sub_cancel_left]

/-! ### Lattice points of a convex set -/

lemma latConvex_of_convex {ℓ : ℝ} {A : Set Plane} (hA : Convex ℝ A) (τ : Plane)
    {P0 : Finset (ℤ × ℤ)} (hP : ∀ p, p ∈ P0 ↔ triPoint ℓ p + τ ∈ A) : LatConvex P0 := by
  intro p hp q hq r a b ha hb hab e1 e2
  rw [hP] at hp hq ⊢
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have hab' : (0 : ℝ) < a + b := by exact_mod_cast hab
  have h := hA hp hq (div_nonneg ha' hab'.le) (div_nonneg hb' hab'.le)
    (by rw [← add_div, div_self hab'.ne'])
  have e1' : ((a : ℝ) + b) * r.1 = a * p.1 + b * q.1 := by exact_mod_cast e1
  have e2' : ((a : ℝ) + b) * r.2 = a * p.2 + b * q.2 := by exact_mod_cast e2
  have f1 : (r.1 : ℝ) = a / (a + b) * p.1 + b / (a + b) * q.1 := by
    field_simp; linarith
  have f2 : (r.2 : ℝ) = a / (a + b) * p.2 + b / (a + b) * q.2 := by
    field_simp; linarith
  have f3 : (a : ℝ) / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab'.ne']
  have e : triPoint ℓ r + τ = ((a : ℝ) / (a + b)) • (triPoint ℓ p + τ) +
      ((b : ℝ) / (a + b)) • (triPoint ℓ q + τ) := by
    set α : ℝ := (a : ℝ) / (a + b)
    set γ : ℝ := (b : ℝ) / (a + b)
    ext i
    fin_cases i
    · simp only [triPoint, Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simp only [f1, f2, WithLp.ofLp_toLp, Matrix.cons_val_zero]
      linear_combination (-(τ 0)) * f3
    · simp only [triPoint, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simp only [f2, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination (-(τ 1)) * f3
  rw [e]; exact h

/-- The width of `Λ` bounds the determinants. -/
lemma dt_le (hc : IsCompact Λ) (hconv : Convex ℝ Λ) (hint : (interior Λ).Nonempty) {P : ℝ}
    (hP0 : 0 ≤ P) (hP : μH[1] (frontier Λ) ≤ ENNReal.ofReal P) {ℓ : ℝ} (hℓ : 0 < ℓ) {τ : Plane}
    {p q : ℤ × ℤ} (hp : triPoint ℓ p + τ ∈ Λ) (hq : triPoint ℓ q + τ ∈ Λ) (v : ℤ × ℤ) :
    ((dt v p - dt v q : ℤ) : ℝ) ≤ √(hexNat v) * (P / (√3 * ℓ)) := by
  have h3 : 0 < √3 := by positivity
  have hs : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  by_cases hv : v = 0
  · have : dt v p - dt v q = 0 := by rw [hv]; simp [dt]
    rw [this, Int.cast_zero]; positivity
  have hn : (1 : ℝ) ≤ hexNat v := one_le_hexNat ⟨v, hv⟩
  set n : ℝ := (hexNat v : ℝ) with hnd
  have hn0 : 0 < √n := Real.sqrt_pos.mpr (by linarith)
  have hnn : √n * √n = n := Real.mul_self_sqrt (by linarith)
  have hc0 := hexNat_cast v
  rw [← hnd] at hc0
  have h := width_le hc hconv hint hP0 hP (α := -(√3 / 2 * v.2) / √n)
    (β := (v.1 + v.2 / 2) / √n) (by
      rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]
      rw [pow_two √n, hnn, hc0]
      linear_combination (v.2 : ℝ) ^ 2 / 4 * hs) hq hp
  have x0 : (triPoint ℓ p + τ) 0 - (triPoint ℓ q + τ) 0 =
      ℓ * ((p.1 + p.2 / 2) - (q.1 + q.2 / 2)) := by
    simp [triPoint]; ring
  have x1 : (triPoint ℓ p + τ) 1 - (triPoint ℓ q + τ) 1 = ℓ * (√3 / 2 * (p.2 - q.2)) := by
    simp [triPoint]; ring
  rw [x0, x1] at h
  have e : -(√3 / 2 * v.2) / √n * (ℓ * ((p.1 + p.2 / 2) - (q.1 + q.2 / 2))) +
      (v.1 + v.2 / 2) / √n * (ℓ * (√3 / 2 * (p.2 - q.2))) =
        √3 / 2 * ℓ * ((dt v p - dt v q : ℤ) : ℝ) / √n := by
    unfold dt; push_cast; ring
  rw [e, div_le_iff₀ hn0] at h
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith

/-! ### The reference configuration -/

lemma spc_sq_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 3) :
    spc (1 + η) ^ 2 ≤ aLJ ^ 2 * (1 - η / 4) := by
  have ha := aLJ_pos
  have h2 := spc_pow_six (t := 1 + η) (by linarith)
  have h3 : 0 ≤ 1 - η / 4 := by linarith
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  rw [← pow_mul, show 2 * 3 = 6 from rfl, h2, mul_pow, ← pow_mul, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  have h4 : 1 - 3 * η / 4 ≤ (1 - η / 4) ^ 3 := by
    have e : (1 - η / 4) ^ 3 = 1 - 3 * η / 4 + η ^ 2 * (3 / 16 - η / 64) := by ring
    rw [e]
    have := mul_nonneg (sq_nonneg η) (show 0 ≤ 3 / 16 - η / 64 by linarith)
    linarith
  have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 1 + η by linarith)
  refine le_trans ?_ h5
  nlinarith

lemma sqrt3_bounds : 1.732 ≤ √3 ∧ √3 ≤ 1.7321 := by
  constructor
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

/-- `1/ρ₀ ≥ 0.849`. -/
lemma inv_rho {ρ : ℝ} (hρ : 0 < ρ) (hρ0 : ρ ≤ 2 / (√3 * aLJ ^ 2)) :
    √3 / 2 * aLJ ^ 2 ≤ ρ⁻¹ ∧ 0.849 ≤ √3 / 2 * aLJ ^ 2 := by
  have ha := aLJ_pos
  constructor
  · rw [le_div_iff₀ (by positivity)] at hρ0
    rw [inv_eq_one_div, le_div_iff₀ hρ]
    linarith
  · have h1 := mul_le_mul sqrt3_bounds.1 le_aLJ_sq (by norm_num) (by positivity)
    norm_num at h1 ⊢
    linarith

lemma hard_k {ρ k : ℝ} (hρ : 0 < ρ) (hρ0 : ρ ≤ 2 / (√3 * aLJ ^ 2)) {N : ℕ} (hN : 1 ≤ N)
    (h : HardBox ρ k N Λ) : 1.84 ≤ k := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN0
  have hv : volume Λ ≠ 0 := by
    rw [h.area]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨g1, g2⟩ := inv_rho hρ hρ0
  have hk0 : 0 ≤ k := by
    by_contra hk
    have h1 : μH[1] (frontier Λ) ≤ ENNReal.ofReal 0 := by
      refine h.perimeter.trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_nonpos_of_nonpos_of_nonneg (not_le.mp hk).le hsN.le
    obtain ⟨c, hw⟩ := hard_widths h.compact h.convex hv le_rfl h1
    have h2 := vol_le_widths h.compact hw (by norm_num)
    norm_num at h2
    exact hv h2
  obtain ⟨c, hw⟩ := hard_widths h.compact h.convex hv (by positivity) h.perimeter
  have h2 := vol_le_widths h.compact hw (by positivity)
  rw [h.area, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have h3 : k * √N / 2 * (k * √N / 2) = N * (k ^ 2 / 4) := by
    have := Real.mul_self_sqrt hN0.le
    linear_combination k ^ 2 / 4 * this
  rw [h3, div_eq_mul_inv] at h2
  have h4 := le_of_mul_le_mul_left h2 hN0
  refine le_of_sq_le_sq ?_ hk0
  norm_num at g2 ⊢
  linarith

theorem exists_reference {ρ k : ℝ} (hρ : 0 < ρ) (hρ0 : ρ ≤ 2 / (√3 * aLJ ^ 2)) {N : ℕ}
    (hN : 1 ≤ N) (hNk : (5.9 * k) ^ 2 ≤ N) (h : HardBox ρ k N Λ) :
    ∃ (t : ℝ) (τ : Plane) (p : Fin N → ℤ × ℤ), 1 ≤ t ∧ t ≤ 2 ∧ Function.Injective p ∧
      (∀ i, Metric.closedBall (triPoint (spc t) (p i) + τ) 1e-6 ⊆ Λ) ∧
      excess (fun i => triPoint (spc t) (p i)) ≤ (180 * k + 70) * √N := by
  classical
  have ha := aLJ_pos
  have hk := hard_k hρ hρ0 hN h
  have hk0 : 0 < k := lt_of_lt_of_le (by norm_num) hk
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN0
  have hsN1 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.mpr hN1
  have hss : √(N : ℝ) * √N = N := Real.mul_self_sqrt hN0.le
  have hkN : 5.9 * k ≤ √N := Real.le_sqrt_of_sq_le hNk
  obtain ⟨g1, g2⟩ := inv_rho hρ hρ0
  have hv : volume Λ ≠ 0 := by
    rw [h.area]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hint := interior_nonempty_of_volume h.compact h.convex hv
  set P := k * √N with hP
  have hP0 : 0 < P := by positivity
  have hP1 : 1.84 ≤ P := by
    have := mul_le_mul hk hsN1 zero_le_one hk0.le; linarith
  obtain ⟨c, hw⟩ := hard_widths h.compact h.convex hv hP0.le h.perimeter
  -- the compressed spacing
  set η := 2e-5 * k / √N with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 4e-6 := by
    rw [hη, div_le_iff₀ hsN]
    norm_num at hkN ⊢; linarith
  have hηN : η * N = 2e-5 * P := by
    rw [hη, hP]; field_simp; rw [pow_two, hss]
  set t := 1 + η with ht
  have ht1 : 1 ≤ t := by linarith
  have ht2 : t ≤ 2 := by norm_num at hη1; linarith
  set ℓ := spc t with hℓ
  have hℓ0 : 0 < ℓ := spc_pos ht1
  have hℓ1 : 0.88 ≤ ℓ := spc_ge ht1 ht2
  have hℓ2 : ℓ ^ 2 ≤ aLJ ^ 2 * (1 - η / 4) := spc_sq_le hη0.le (by norm_num at hη1; linarith)
  -- the eroded container
  set A := erode (2 * 1e-6) Λ with hA
  have hAsub : A ⊆ Λ := erode_sub h.convex _
  have hAc : IsCompact A := h.compact.of_isClosed_subset (erode_closed h.compact.isClosed _) hAsub
  have hAconv : Convex ℝ A := erode_convex h.convex _
  have hAv : ENNReal.ofReal (N * (√3 / 2 * ℓ ^ 2)) ≤ volume A := by
    have h1 := vol_erode h.compact h.convex hw (fun _ => by positivity)
      (show (0 : ℝ) ≤ 2 * 1e-6 by norm_num)
    rw [h.area, ← tsub_le_iff_right, ← ENNReal.ofReal_sub _ (by positivity)] at h1
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
    have h2 : (N : ℝ) * (√3 / 2 * ℓ ^ 2) ≤ N * (√3 / 2 * (aLJ ^ 2 * (1 - η / 4))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hℓ2 (by positivity)) hN0.le
    have h3 : (N : ℝ) * (√3 / 2 * (aLJ ^ 2 * (1 - η / 4))) =
        N * (√3 / 2 * aLJ ^ 2) - √3 / 2 * aLJ ^ 2 * (η * N) / 4 := by ring
    have h4 : (N : ℝ) * (√3 / 2 * aLJ ^ 2) ≤ N / ρ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left g1 hN0.le
    have h5 : 0.849 * P ≤ √3 / 2 * aLJ ^ 2 * P := mul_le_mul_of_nonneg_right g2 hP0.le
    rw [h3, hηN] at h2
    norm_num at h2 h5 ⊢
    linarith
  obtain ⟨τ, hτ⟩ := exists_translate hℓ0 hAc hN hAv
  have hfin := finite_lattice hℓ0 hAc.isBounded τ
  have hP0c : LatConvex hfin.toFinset :=
    latConvex_of_convex (ℓ := ℓ) hAconv τ fun p => by rw [hfin.mem_toFinset]; rfl
  obtain ⟨S, hSP, hScard, hSc⟩ := exists_initial hP0c (N := N)
    (by rwa [← Set.ncard_eq_toFinset_card _ hfin])
  have hSA : ∀ p ∈ S, triPoint ℓ p + τ ∈ A := fun p hp => (hfin.mem_toFinset).mp (hSP hp)
  have e : Fin N ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
  refine ⟨t, τ, fun i => (e i).1, ht1, ht2, Subtype.val_injective.comp e.injective, fun i => ?_, ?_⟩
  · exact erode_ball h.convex (by norm_num) (hSA _ (e i).2)
  have hD : 0 ≤ P / (√3 * ℓ) := by positivity
  have hexc := excess_lattice_le ht1 ht2 hSc hD (fun p hp q hq v =>
    dt_le h.compact h.convex hint hP0.le h.perimeter hℓ0 (hAsub (hSA p hp)) (hAsub (hSA q hq)) v) e
  refine hexc.trans ?_
  -- numbers
  have hA6 := A6_bounds.2
  have hA60 := A6_pos
  have he : |eTri| ≤ 3.4 := by
    have := eTri_bounds.2
    rw [abs_of_neg eTri_neg]; norm_num at this ⊢; linarith
  have n1 : (N : ℝ) * |eTri| * (t - 1) ^ 2 ≤ P := by
    have e1 : (N : ℝ) * |eTri| * (t - 1) ^ 2 = |eTri| * η * (η * N) := by rw [ht]; ring
    rw [e1, hηN]
    have h1 : |eTri| * η ≤ 3.4 * 4e-6 := mul_le_mul he hη1 hη0.le (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2e-5 * P by positivity)
    norm_num at h2 ⊢; linarith
  have n2 : P / (√3 * ℓ) ≤ 0.66 * P := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul sqrt3_bounds.1 hℓ1 (by norm_num) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 0.66 * P by positivity)
    norm_num at h2 ⊢; linarith
  have n3 : t * A6 ≤ 1.061 := by
    have h1 : t ≤ 1 + 4e-6 := by rw [ht]; linarith
    have h2 := mul_le_mul h1 hA6 hA60.le (by norm_num)
    norm_num at h2 ⊢; linarith
  have n4 : 115.5 * (t * A6) * (P / (√3 * ℓ) + 1) ≤ 115.5 * 1.061 * (0.66 * P + 1) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  have e1 : (180 * k + 70) * √N = 180 * P + 70 * √N := by rw [hP]; ring
  rw [e1]
  norm_num at n4 hP1 ⊢
  linarith

/-! ### Translations -/

lemma excess_translate {N : ℕ} (x : Fin N → Plane) (τ : Plane) :
    excess (x + fun _ => τ) = excess x := by
  unfold excess energy
  simp only [Pi.add_apply, dist_add_right]

lemma partZ_translate {N : ℕ} (hm : MeasurableSet Λ) (τ : Plane) (β : ℝ) :
    partZ (volume.restrict (Set.univ.pi fun _ : Fin N => {z | z + τ ∈ Λ})) excess β =
      partZ (volume.restrict (Set.univ.pi fun _ : Fin N => Λ)) excess β := by
  have hmp := measurePreserving_add_right (volume : Measure (Fin N → Plane)) fun _ => τ
  have hΩ : MeasurableSet (Set.univ.pi fun _ : Fin N => Λ) := MeasurableSet.univ_pi fun _ => hm
  have hr := hmp.restrict_preimage hΩ
  have e : (fun x : Fin N → Plane => x + fun _ => τ) ⁻¹' (Set.univ.pi fun _ : Fin N => Λ) =
      Set.univ.pi fun _ : Fin N => {z | z + τ ∈ Λ} := by
    ext x; simp
  rw [e] at hr
  unfold partZ
  rw [← hr.lintegral_comp (measurable_weight (measurable_excess N) β)]
  refine lintegral_congr fun x => ?_
  rw [excess_translate]

/-! ### Theorem 1.6 (b) -/

lemma gibbs_eq (β : ℝ) (Λ : Set Plane) (N : ℕ) :
    gibbs β Λ N = boltz (volume.restrict (Set.univ.pi fun _ : Fin N => Λ)) excess β := by
  have h1 : (fun x : Fin N → Plane => energy x) = fun x => excess x + N * eTri := by
    funext x; unfold excess; ring
  unfold gibbs gibbsWeight
  rw [boltz_eq _ (fun x => energy x), h1, boltz_shift (measurable_excess N)]

section

variable {β ρ k : ℝ} {N : ℕ}

lemma cM_pos (hρ : 0 < ρ) (hk : 0 < k) : 0 < cM ρ k := by
  have := aLJ_pos
  have := Real.pi_pos
  unfold cM; positivity

/-- The argument of the logarithm in `c_B` is at least `e`. -/
lemma cB_ge (hρ : 0 < ρ) (hρ0 : ρ ≤ 2 / (√3 * aLJ ^ 2)) (hk : 0 < k) : 2 ≤ cB ρ k := by
  have ha := aLJ_pos
  have hpi := Real.pi_pos
  have h1 := (inv_rho hρ hρ0).1
  have h2 : 1 ≤ cM ρ k := by
    have h3 : √3 / 2 * aLJ ^ 2 ≤ ρ⁻¹ + k * aLJ / √2 + π * aLJ ^ 2 / 2 := by
      have : 0 ≤ k * aLJ / √2 := by positivity
      have : 0 ≤ π * aLJ ^ 2 / 2 := by positivity
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * (aLJ ^ 2)⁻¹ by positivity)
    have h5 : 4 * (aLJ ^ 2)⁻¹ * (√3 / 2 * aLJ ^ 2) = 2 * √3 := by field_simp; norm_num
    unfold cM
    linarith [sqrt3_bounds.1]
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h3 : Real.exp 1 ≤
      Real.exp 1 ^ 2 * (2 * 49 ^ 6 * 1.545) * 2400 * cM ρ k / π := by
    rw [le_div_iff₀ hpi]
    have h4 : Real.exp 1 * π ≤ Real.exp 1 * (2 * 49 ^ 6 * 1.545 * 2400) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.pi_lt_d2]) (by positivity)
    have h5 : Real.exp 1 * (2 * 49 ^ 6 * 1.545 * 2400) ≤
        Real.exp 1 ^ 2 * (2 * 49 ^ 6 * 1.545 * 2400) := by
      refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
      rw [pow_two]; exact le_mul_of_one_le_left (by positivity) he
    have h6 : Real.exp 1 ^ 2 * (2 * 49 ^ 6 * 1.545 * 2400) * 1 ≤
        Real.exp 1 ^ 2 * (2 * 49 ^ 6 * 1.545 * 2400) * cM ρ k :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have h7 := Real.log_le_log (Real.exp_pos 1) h3
  rw [Real.log_exp] at h7
  unfold cB; linarith

/-- `c_B ≤ 67 + 2 log c_m`. -/
theorem cB_le (hρ : 0 < ρ) (hk : 0 < k) : cB ρ k ≤ 67 + 2 * Real.log (cM ρ k) := by
  have hpi := Real.pi_pos
  have hc := cM_pos hρ hk
  set X := Real.exp 1 ^ 2 * (2 * 49 ^ 6 * 1.545) * 2400 / π with hX
  have hX0 : 0 < X := by positivity
  have h1 : X ≤ 2.42e14 := by
    rw [hX, div_le_iff₀ hpi]
    have h2 := mul_le_mul_of_nonneg_right exp_one_sq_le
      (show (0 : ℝ) ≤ 2 * 49 ^ 6 * 1.545 * 2400 by norm_num)
    have h3 := Real.pi_gt_d6
    norm_num at h2 h3 ⊢
    linarith
  have h2 : 2 * Real.log X ≤ 67 := by
    have h3 : 2 * Real.log X = Real.log (X ^ 2) := by rw [Real.log_pow]; norm_num
    rw [h3, Real.log_le_iff_le_exp (by positivity)]
    have h4 : Real.exp 67 = Real.exp 1 ^ 67 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    refine (pow_le_pow_left₀ hX0.le h1 2).trans (le_trans ?_ (pow_le_pow_left₀ (by norm_num)
      (show (2.7182 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 67))
    norm_num
  have e : Real.exp 1 ^ 2 * (2 * 49 ^ 6 * 1.545) * 2400 * cM ρ k / π = X * cM ρ k := by
    rw [hX]; ring
  unfold cB
  rw [e, Real.log_mul hX0.ne' hc.ne']
  linarith

lemma hard_ae (Λ : Set Plane) (N : ℕ) :
    ∀ᵐ x ∂((volume : Measure (Fin N → Plane)).restrict (Set.univ.pi fun _ : Fin N => Λ)),
      Function.Injective x :=
  ae_restrict_of_ae (ae_iff.mpr (volume_not_injective N))

lemma hard_nonneg (Λ : Set Plane) (N : ℕ) :
    ∀ᵐ x ∂((volume : Measure (Fin N → Plane)).restrict (Set.univ.pi fun _ : Fin N => Λ)),
      0 ≤ excess x := by
  obtain ⟨D⟩ := exists_localData
  filter_upwards [hard_ae Λ N] with x hx using excess_nonneg D.toAuxData hx

/-- The number of squares. -/
lemma hard_cells (hρ : 0 < ρ) (hk : 0 < k) (hN : 1 ≤ N) (h : HardBox ρ k N Λ) :
    ∃ M : Finset (ℤ × ℤ), (∀ z ∈ Λ, cellIdx (aLJ / 2) z ∈ M) ∧
      (M.card : ℝ) * (aLJ / 2) ^ 2 ≤ N / ρ + aLJ * (k * √N) + aLJ ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hv : volume Λ ≠ 0 := by
    rw [h.area]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨c, hw⟩ := hard_widths h.compact h.convex hv (by positivity) h.perimeter
  obtain ⟨M, h1, h2⟩ := cells_convex h.compact h.convex hw (fun _ => by positivity)
    (show (0 : ℝ) ≤ N / ρ by positivity) h.area.le
  exact ⟨M, h1, h2.trans (le_of_eq (by ring))⟩

/-- The partition function of the hard wall ensemble is positive and finite. -/
lemma hard_finite (hβ : 4e10 ≤ β) (hρ : 0 < ρ) (hk : 0 < k) (hN : 1 ≤ N) (h : HardBox ρ k N Λ) :
    partZ (volume.restrict (Set.univ.pi fun _ : Fin N => Λ)) excess β ≠ 0 ∧
    partZ (volume.restrict (Set.univ.pi fun _ : Fin N => Λ)) excess β ≠ ⊤ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · intro h0
    unfold partZ at h0
    rw [lintegral_eq_zero_iff (measurable_weight (measurable_excess N) β)] at h0
    have h1 : ∀ᵐ x ∂((volume : Measure (Fin N → Plane)).restrict
        (Set.univ.pi fun _ : Fin N => Λ)), False := by
      filter_upwards [h0] with x hx
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hx
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero, volume_pi_pi,
      Finset.prod_const, h.area] at h1
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by positivity)).ne' h1
  · obtain ⟨M, hM, -⟩ := hard_cells hρ hk hN h
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (free_volume_le (N := N) (u := β) (by norm_num at hβ ⊢; linarith) Λ M hM)

lemma hard_two {ρ k : ℝ} (hρ : 0 < ρ) (hρ0 : ρ ≤ 2 / (√3 * aLJ ^ 2)) (hN : 1 ≤ N)
    (hNk : (5.9 * k) ^ 2 ≤ N) (h : HardBox ρ k N Λ) : (2 : ℝ) ≤ N := by
  refine le_trans ?_ hNk
  have := pow_le_pow_left₀ (by norm_num) (mul_le_mul_of_nonneg_left (hard_k hρ hρ0 hN h)
    (show (0 : ℝ) ≤ 5.9 by norm_num)) 2
  norm_num at this ⊢; linarith

/-- The lower bound for the partition function. -/
theorem hard_lower (hβ : 4e10 ≤ β) (hρ : 0 < ρ) (hρ0 : ρ ≤ 2 / (√3 * aLJ ^ 2)) (hN : 1 ≤ N)
    (hNk : (5.9 * k) ^ 2 ≤ N) (h : HardBox ρ k N Λ) :
    ∃ dc : ℝ, 0 ≤ dc ∧ dc ≤ (180 * k + 70) * √N ∧
      ENNReal.ofReal ((N.factorial : ℝ) * (π / (Real.exp 1 * 2400 * β)) ^ N *
        Real.exp (-β * dc)) ≤
        partZ (volume.restrict (Set.univ.pi fun _ : Fin N => Λ)) excess β := by
  have hβ0 : 0 < β := by norm_num at hβ; linarith
  obtain ⟨t, τ, p, ht1, ht2, hpi', hball, hexc⟩ := exists_reference hρ hρ0 hN hNk h
  refine ⟨excess fun i => triPoint (spc t) (p i), ?_, hexc, ?_⟩
  · obtain ⟨D⟩ := exists_localData
    refine excess_nonneg D.toAuxData fun i j hij => ?_
    by_contra hne
    have := triPoint_sep (spc_ge ht1 ht2) (hpi'.ne hne)
    rw [show triPoint (spc t) (p i) = triPoint (spc t) (p j) from hij, sub_self, norm_zero] at this
    norm_num at this
  · have hlow := free_lower (Λ := {z | z + τ ∈ Λ}) (β := β) (C := 2400) (spc_ge ht1 ht2) hpi'
      (fun i z hz => by
        refine hball i ?_
        rw [Metric.mem_closedBall] at hz ⊢
        rwa [dist_add_right]) (by norm_num) (C2_le (spc_ge ht1 ht2)) hβ0
      (by norm_num at hβ ⊢; linarith)
    rwa [partZ_translate h.compact.isClosed.measurableSet] at hlow

/-- The upper bound for the partition function. -/
theorem hard_upper {u : ℝ} (hu : 2e10 ≤ u) (hρ : 0 < ρ) (hρ0 : ρ ≤ 2 / (√3 * aLJ ^ 2))
    (hN : 1 ≤ N) (hNk : (5.9 * k) ^ 2 ≤ N) (h : HardBox ρ k N Λ) :
    partZ (volume.restrict (Set.univ.pi fun _ : Fin N => Λ)) excess u ≤
      ENNReal.ofReal ((cM ρ k * (2 * 49 ^ 6 * 1.545) * N / (2 * u)) ^ N) := by
  have ha := aLJ_pos
  have hpi := Real.pi_pos
  have hu0 : 0 < u := by norm_num at hu; linarith
  have hk : 0 < k := lt_of_lt_of_le (by norm_num) (hard_k hρ hρ0 hN h)
  have hN2 := hard_two hρ hρ0 hN hNk h
  have hN0 : (0 : ℝ) < N := by linarith
  have hc := cM_pos hρ hk
  obtain ⟨M, hM, hMc⟩ := hard_cells hρ hk hN h
  have hMc' : (M.card : ℝ) ≤ cM ρ k * N := by
    have h1 : (M.card : ℝ) ≤ 4 * (aLJ ^ 2)⁻¹ * (N / ρ + aLJ * (k * √N) + aLJ ^ 2) := by
      have h2 := mul_le_mul_of_nonneg_left hMc (show 0 ≤ 4 * (aLJ ^ 2)⁻¹ by positivity)
      have e : 4 * (aLJ ^ 2)⁻¹ * ((M.card : ℝ) * (aLJ / 2) ^ 2) = M.card := by field_simp; ring
      linarith
    refine h1.trans ?_
    have h2 : √(N : ℝ) ≤ N / √2 := by
      rw [le_div_iff₀ (by positivity), ← Real.sqrt_mul hN0.le]
      refine Real.sqrt_le_iff.mpr ⟨hN0.le, ?_⟩
      nlinarith
    have h3 : aLJ * (k * √N) ≤ N * (k * aLJ / √2) := by
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ aLJ * k by positivity)
      calc aLJ * (k * √N) = aLJ * k * √N := by ring
        _ ≤ aLJ * k * (N / √2) := this
        _ = _ := by ring
    have h4 : aLJ ^ 2 ≤ N * (π * aLJ ^ 2 / 2) := by
      have h5 : 1 ≤ N * (π / 2) := by nlinarith [Real.pi_gt_three]
      have := mul_le_mul_of_nonneg_right h5 (show 0 ≤ aLJ ^ 2 by positivity)
      linarith
    have h5 : N / ρ + aLJ * (k * √N) + aLJ ^ 2 ≤
        N * (ρ⁻¹ + k * aLJ / √2 + π * aLJ ^ 2 / 2) := by
      rw [div_eq_mul_inv]; linarith
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_)
    unfold cM; ring
  refine (free_volume_le (N := N) hu Λ M hM).trans
    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ N))
  exact (mul_le_mul_of_nonneg_right hMc' (by positivity)).trans (le_of_eq (by ring))

/-- The expected excess for `N ≥ (5.9 k)²`. -/
theorem hard_expect (hβ : 4e10 ≤ β) (hρ : 0 < ρ) (hρ0 : ρ ≤ 2 / (√3 * aLJ ^ 2)) (hN : 1 ≤ N)
    (hNk : (5.9 * k) ^ 2 ≤ N) (h : HardBox ρ k N Λ) :
    ∫⁻ x, ENNReal.ofReal (excess x) ∂(gibbs β Λ N) ≤
      ENNReal.ofReal (cB ρ k * N * (1 / β) + 2 * (180 * k + 70) * √N) := by
  have hpi := Real.pi_pos
  have hβ0 : 0 < β := by norm_num at hβ; linarith
  have hk : 0 < k := lt_of_lt_of_le (by norm_num) (hard_k hρ hρ0 hN h)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hc := cM_pos hρ hk
  obtain ⟨h0, htop⟩ := hard_finite hβ hρ hk hN h
  obtain ⟨dc, hdc0, hexc, hlow⟩ := hard_lower hβ hρ hρ0 hN hNk h
  have hup := hard_upper (u := β / 2) (by norm_num at hβ ⊢; linarith) hρ hρ0 hN hNk h
  rw [show 2 * (β / 2) = β by ring] at hup
  have hcB := cB_ge hρ hρ0 hk
  have harg : cM ρ k * (2 * 49 ^ 6 * 1.545) * Real.exp 1 ^ 2 * 2400 / π =
      Real.exp (cB ρ k / 2) := by
    unfold cB
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (by positivity)]
    ring
  have hratio := pow_ratio (N := N) (A := cM ρ k * (2 * 49 ^ 6 * 1.545)) (C := 2400)
    (by positivity) (by norm_num) hβ0 harg.le
  have hr : partZ (volume.restrict (Set.univ.pi fun _ : Fin N => Λ)) excess (β / 2) ≤
      ENNReal.ofReal (Real.exp (N * (cB ρ k / 2) + β * dc)) *
        partZ (volume.restrict (Set.univ.pi fun _ : Fin N => Λ)) excess β := by
    refine hup.trans ((ENNReal.ofReal_le_ofReal hratio).trans ?_)
    refine le_trans (le_of_eq ?_) (mul_le_mul_right hlow _)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_add]
    congr 1
    have e1 : Real.exp (β * dc) * Real.exp (-β * dc) = 1 := by
      rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
    linear_combination (-(Real.exp (N * (cB ρ k / 2)) * ((N.factorial : ℝ) *
      (π / (Real.exp 1 * 2400 * β)) ^ N))) * e1
  rw [gibbs_eq]
  refine (expect_le (measurable_excess N) (hard_nonneg Λ N) hβ0 h0 htop ?_ hr).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · have h1 := mul_le_mul hN1 hcB (by norm_num) hN0.le
    have h2 : 0 ≤ β * dc := by positivity
    linarith
  · have e1 : 2 * (N * (cB ρ k / 2) + β * dc) / β = cB ρ k * N * (1 / β) + 2 * dc := by
      field_simp
    rw [e1]
    linarith

end

/-- Theorem 1.6 (b). -/
theorem canonicalHardWall : CanonicalHardWall := by
  intro β hβ ρ k hρ hρ0 N hN Λ h
  have hβ0 : 0 < β := by norm_num at hβ; linarith
  have hk1 := hard_k hρ hρ0 hN h
  have hk : 0 < k := lt_of_lt_of_le (by norm_num) hk1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN0
  have hss : √(N : ℝ) * √N = N := Real.mul_self_sqrt hN0.le
  obtain ⟨h0, htop⟩ := hard_finite hβ hρ hk hN h
  have hprob : IsProbabilityMeasure (gibbs β Λ N) := by
    rw [gibbs_eq]; exact boltz_prob (measurable_excess N) h0 htop
  have hcB := cB_ge hρ hρ0 hk
  refine ⟨hprob, fun hNk => hard_expect hβ hρ hρ0 hN hNk h, fun R ε hR hε hεa => ?_⟩
  have hC := Creg_pos R ε
  by_cases hNk : (5.9 * k) ^ 2 ≤ N
  · have h1 : ∀ᵐ x ∂(gibbs β Λ N), ENNReal.ofReal ((nBad R ε x : ℝ) / N) ≤
        ENNReal.ofReal (Creg R ε / N) * ENNReal.ofReal (excess x) := by
      rw [gibbs_eq]
      filter_upwards [boltz_ac.ae_le (hard_ae Λ N)] with x hx
      rw [← ENNReal.ofReal_mul (by positivity), div_mul_eq_mul_div]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (localOrderExplicit R ε hR hε hεa N x hx) hN0.le)
    refine (lintegral_mono_ae h1).trans ?_
    rw [lintegral_const_mul _ (measurable_excess N).ennreal_ofReal]
    refine (mul_le_mul_right (hard_expect hβ hρ hρ0 hN hNk h) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have e : 1 / √(N : ℝ) = √N / N := by
      rw [div_eq_div_iff hsN.ne' hN0.ne', one_mul, hss]
    rw [div_eq_mul_one_div (2 * (180 * k + 70)), e]
    field_simp
  · -- the bound is trivial
    have h1 : ∀ x : Fin N → Plane, ENNReal.ofReal ((nBad R ε x : ℝ) / N) ≤ 1 := by
      intro x
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ((div_le_one hN0).mpr ?_)
      have h2 : nBad R ε x ≤ N := by
        unfold nBad
        have := Nat.card_le_card_of_injective (fun i : {i : Fin N // ¬ Good R ε x i} => i.1)
          Subtype.val_injective
        rwa [Nat.card_eq_fintype_card (α := Fin N), Fintype.card_fin] at this
      exact_mod_cast h2
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_one, measure_univ, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : √(N : ℝ) ≤ 5.9 * k := by
      refine (Real.sqrt_le_left (by positivity)).mpr (not_le.mp hNk).le
    have h3 : 1 ≤ 2 * (180 * k + 70) / √N := by
      rw [le_div_iff₀ hsN]; norm_num at h2 ⊢; linarith
    have h4 : 1 ≤ Creg R ε := by
      unfold Creg
      have a1 : (1 : ℝ) ≤ 1 + (1 + 2.1 * (nuR R : ℝ)) ^ 2 := by
        linarith [sq_nonneg (1 + 2.1 * (nuR R : ℝ))]
      have a2 : (1 : ℝ) ≤ 4.01e7 + 3 * (tauR R ε ^ 2)⁻¹ := by
        have : 0 ≤ 3 * (tauR R ε ^ 2)⁻¹ := by positivity
        have h9 : (1 : ℝ) ≤ 4.01e7 := by norm_num
        linarith
      exact one_le_mul_of_one_le_of_one_le a1 a2
    have h5 : 0 ≤ cB ρ k * (1 / β) := by positivity
    exact one_le_mul_of_one_le_of_one_le h4 (by linarith)

end LJ.Local
