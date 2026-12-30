import LJLocal.GibbsSecond
import LJLocal.HardLat
import LJLocal.HardGeom
import LJLocal.LatPair

/-!
# Gibbs states: boundary terms

All interactions across the boundary of a square of side `L` have expectation `O(L^{3/2})`: split
according to whether the distance from the boundary is at least `√L`.
-/

open MeasureTheory Filter Set
open scoped ENNReal

namespace LJ.Local

open LJ

variable {P : Measure Config} {β μ : ℝ}

/-! ### Squares inside squares -/

/-- The vector `(c, c)`. -/
noncomputable def dg (c : ℝ) : Plane := !₂[c, c]

lemma dg_apply (c : ℝ) (i : Fin 2) : dg c i = c := by fin_cases i <;> simp [dg]

/-- The points of the square at distance at least `m` from its boundary. -/
noncomputable def innerSq (z : Plane) (s m : ℝ) : Set Plane := square (z + dg m) (s - 2 * m)

lemma mem_innerSq {z x : Plane} {s m : ℝ} :
    x ∈ innerSq z s m ↔ ∀ i, z i + m ≤ x i ∧ x i < z i + s - m := by
  refine forall_congr' fun i => ?_
  have e : (z + dg m) i = z i + m := by rw [PiLp.add_apply, dg_apply]
  rw [e]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma innerSq_subset {z : Plane} {s m : ℝ} (hm : 0 ≤ m) : innerSq z s m ⊆ square z s := by
  intro x hx i
  have h := mem_innerSq.mp hx i
  constructor <;> linarith [h.1, h.2]

lemma le_norm_of_inner {z x y : Plane} {s m : ℝ} (hx : x ∈ innerSq z s m)
    (hy : y ∉ square z s) : m ≤ ‖x - y‖ := by
  have h1 := mem_innerSq.mp hx
  have h2 : ∃ i, ¬(z i ≤ y i ∧ y i < z i + s) := by
    by_contra h; push Not at h; exact hy h
  obtain ⟨i, hi⟩ := h2
  refine le_trans ?_ (abs_coord_le (x - y) i)
  have e : (x - y) i = x i - y i := rfl
  rw [e]
  by_cases h3 : z i ≤ y i
  · have h4 : z i + s ≤ y i := by by_contra h; exact hi ⟨h3, not_le.mp h⟩
    rw [abs_sub_comm]
    exact le_trans (by linarith [(h1 i).2]) (le_abs_self _)
  · exact le_trans (by linarith [(h1 i).1, not_le.mp h3]) (le_abs_self _)

/-- The weight of a point of the square of side `s`. -/
noncomputable def wgt (z : Plane) (s m : ℝ) (x : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + m ^ 2)⁻¹ + (innerSq z s m)ᶜ.indicator (fun _ => 1) x

lemma measurableSet_innerSq (z : Plane) (s m : ℝ) : MeasurableSet (innerSq z s m) :=
  measurableSet_square _ _

lemma measurable_wgt (z : Plane) (s m : ℝ) : Measurable (wgt z s m) := by
  have h : Measurable ((innerSq z s m)ᶜ.indicator fun _ : Plane => (1 : ℝ≥0∞)) :=
    measurable_const.indicator (measurableSet_innerSq z s m).compl
  exact h.const_add _

lemma dc3_le_wgt {z x y : Plane} {s m : ℝ} (hm : 0 ≤ m) (hy : y ∉ square z s) :
    ENNReal.ofReal (dc3 (x - y)) ≤ wgt z s m x * ENNReal.ofReal (dec (x - y)) := by
  unfold wgt
  by_cases hx : x ∈ innerSq z s m
  · rw [indicator_of_notMem (by simpa using hx), add_zero, ← ENNReal.ofReal_mul (by positivity),
      dc3_eq]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (dec_pos _).le)
    have := pow_le_pow_left₀ hm (le_norm_of_inner hx hy) 2
    exact inv_anti₀ (by positivity) (by linarith)
  · rw [indicator_of_mem (by simpa using hx), add_mul, one_mul]
    exact le_add_left (ENNReal.ofReal_le_ofReal (dc3_le_dec _))

lemma volume_strip {L : ℝ} (hL : 0 ≤ L) :
    volume (square 0 L \ innerSq 0 L √L) ≤ ENNReal.ofReal (4 * (L * √L)) := by
  have hs := Real.sqrt_nonneg L
  by_cases h : 2 * √L ≤ L
  · rw [measure_sdiff (innerSq_subset hs) (measurableSet_square _ _).nullMeasurableSet (by
      unfold innerSq; rw [volume_square _ (by linarith)]; exact ENNReal.ofReal_ne_top)]
    unfold innerSq
    rw [volume_square _ hL, volume_square _ (by linarith), ← ENNReal.ofReal_sub _ (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg √L]
  · refine (measure_mono sdiff_subset).trans ?_
    rw [volume_square _ hL]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith

lemma lintegral_wgt {L : ℝ} (hL : 1 ≤ L) :
    ∫⁻ x in square 0 L, wgt 0 L √L x ≤ ENNReal.ofReal (5 * (L * √L)) := by
  have hL0 : 0 ≤ L := by linarith
  unfold wgt
  rw [lintegral_add_left measurable_const, setLIntegral_const, volume_square _ hL0,
    lintegral_indicator (measurableSet_innerSq _ _ _).compl, lintegral_const, one_mul,
    Measure.restrict_restrict (measurableSet_innerSq _ _ _).compl, Measure.restrict_apply_univ,
    inter_comm, ← sdiff_eq]
  have h1 := volume_strip hL0
  unfold innerSq at h1 ⊢
  refine (add_le_add_right h1 _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : 1 ≤ √L := Real.one_le_sqrt.mpr hL
  have h3 : (1 + √L ^ 2)⁻¹ * L ^ 2 ≤ L * √L := by
    rw [Real.sq_sqrt hL0, inv_mul_eq_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- Campbell's formula with the weight `wgt`. -/
lemma campbell_wgt (hP : Stationary P) {g : Config → Plane → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) (hs : ∀ S z x, g (S.shift z) (x + z) = g S x)
    (hfin : ∫⁻ S, ∫⁻ x in square 0 1, g S x ∂S.meas ∂P ≠ ⊤) {L : ℝ} (hL : 1 ≤ L) :
    ∫⁻ S, ∫⁻ x in square 0 L, wgt 0 L √L x * g S x ∂S.meas ∂P ≤
      (∫⁻ S, ∫⁻ x in square 0 1, g S x ∂S.meas ∂P) * ENNReal.ofReal (5 * (L * √L)) := by
  have hΛ := measurableSet_square 0 L
  have hI : MeasurableSet (innerSq 0 L √L) := measurableSet_square _ _
  have hgS : ∀ S, Measurable (g S) := fun S => hg.comp measurable_prodMk_left
  have e : ∀ S : Config, ∫⁻ x in square 0 L, wgt 0 L √L x * g S x ∂S.meas =
      ENNReal.ofReal (1 + √L ^ 2)⁻¹ * ∫⁻ x in square 0 L, g S x ∂S.meas +
        ∫⁻ x in (innerSq 0 L √L)ᶜ ∩ square 0 L, g S x ∂S.meas := by
    intro S
    unfold wgt
    simp only [add_mul]
    rw [lintegral_add_left ((hgS S).const_mul _), lintegral_const_mul _ (hgS S)]
    congr 1
    rw [← Measure.restrict_restrict hI.compl, ← lintegral_indicator hI.compl]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ (innerSq 0 L √L)ᶜ
    · rw [indicator_of_mem hx, indicator_of_mem hx, one_mul]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  have hm : Measurable fun S : Config => ∫⁻ x in square 0 L, g S x ∂S.meas :=
    Config.measurable_setLIntegral measurable_id hg hΛ
  simp only [e]
  rw [lintegral_add_left (hm.const_mul _), lintegral_const_mul _ hm, campbell_eq hP hg hs hfin hΛ,
    campbell_eq hP hg hs hfin (hI.compl.inter hΛ)]
  set c := ∫⁻ S, ∫⁻ x in square 0 1, g S x ∂S.meas ∂P with hc
  have h1 := lintegral_wgt hL
  have h2 : ∫⁻ x in square 0 L, wgt 0 L √L x = ENNReal.ofReal (1 + √L ^ 2)⁻¹ * volume (square 0 L) +
      volume ((innerSq 0 L √L)ᶜ ∩ square 0 L) := by
    unfold wgt
    rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_indicator hI.compl,
      lintegral_const, one_mul, Measure.restrict_restrict hI.compl, Measure.restrict_apply_univ]
  calc _ = c * ∫⁻ x in square 0 L, wgt 0 L √L x := by rw [h2]; ring
    _ ≤ _ := mul_le_mul_right h1 _

/-! ### The interaction of the two parts of the configuration -/

/-- An upper bound for the attraction between the points inside and outside the square. -/
noncomputable def attr (L : ℝ) (S : Config) : ℝ≥0∞ :=
  ∫⁻ x in square 0 L, nbr (S.out (square 0 L)) x ∂S.meas

lemma measurable_attr (L : ℝ) : Measurable (attr L) := by
  refine Config.measurable_setLIntegral measurable_id ?_ (measurableSet_square 0 L)
  exact measurable_nbr.comp (((Config.measurable_out (measurableSet_square 0 L)).comp
    measurable_fst).prodMk measurable_snd)

lemma attr_le (L : ℝ) (S : Config) :
    attr L S ≤ 16 * ∫⁻ x in square 0 L, wgt 0 L √L x * decS S x ∂S.meas := by
  unfold attr
  have hdS : Measurable (decS S) := measurable_decS.comp measurable_prodMk_left
  have hmu : Measurable fun x => wgt 0 L √L x * decS S x := (measurable_wgt _ _ _).mul hdS
  rw [← lintegral_const_mul _ hmu]
  refine lintegral_mono fun x => ?_
  unfold nbr decS
  have hd : ∀ x : Plane, Measurable fun y => ENNReal.ofReal (dec (x - y)) := fun x =>
    (measurable_dec.comp (measurable_const.sub measurable_id)).ennreal_ofReal
  rw [S.meas_out (measurableSet_square 0 L), ← lintegral_const_mul _ (hd x),
    ← lintegral_const_mul _ ((hd x).const_mul _)]
  refine (setLIntegral_mono' (measurableSet_square 0 L).compl fun y hy => ?_).trans
    (setLIntegral_le_lintegral _ _)
  rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 16 = 16 by simp]
  exact mul_le_mul_right (dc3_le_wgt (Real.sqrt_nonneg L) hy) _

/-- The expected attraction across the boundary is `O(L^{3/2})`. -/
theorem attr_small (hG : IsGibbs β μ P) (hP : Stationary P) (hβ : 0 < β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L → ∫⁻ S, attr L S ∂P ≤ ENNReal.ofReal (K * (L * √L)) := by
  set c := ∫⁻ S, ∫⁻ x in square 0 1, decS S x ∂S.meas ∂P with hc
  have hct : c ≠ ⊤ := pairs_ne_top hG hP hβ
  refine ⟨80 * c.toReal, by positivity, fun L hL => ?_⟩
  have hm : Measurable fun S : Config => ∫⁻ x in square 0 L, wgt 0 L √L x * decS S x ∂S.meas := by
    refine Config.measurable_setLIntegral measurable_id ?_ (measurableSet_square 0 L)
    exact ((measurable_wgt _ _ _).comp measurable_snd).mul measurable_decS
  calc ∫⁻ S, attr L S ∂P ≤ ∫⁻ S, 16 * ∫⁻ x in square 0 L, wgt 0 L √L x * decS S x ∂S.meas ∂P :=
        lintegral_mono (attr_le L)
    _ = 16 * ∫⁻ S, ∫⁻ x in square 0 L, wgt 0 L √L x * decS S x ∂S.meas ∂P :=
        lintegral_const_mul _ hm
    _ ≤ 16 * (c * ENNReal.ofReal (5 * (L * √L))) :=
        mul_le_mul_right (campbell_wgt hP measurable_decS decS_shift hct hL) _
    _ = _ := by
        have h0 : 0 ≤ L * √L := by positivity
        rw [← ENNReal.ofReal_toReal hct, show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by simp,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ENNReal.toReal_ofReal (by positivity)]
        congr 1; ring

/-! ### Lattice sums -/

variable {ℓ : ℝ}

lemma summable_dec_tri (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) : Summable fun v : ℤ × ℤ => dec (triPoint ℓ v) := by
  have h1 : Summable fun v : ℤ × ℤ => dec (triPoint 1 v) := by
    have h := summable_shift (F := dec) (C := 1) (fun z => by
      rw [abs_of_pos (dec_pos z)]; unfold dec; rw [one_div]) 0
    refine h.congr fun v => ?_
    rw [zero_sub, dec_neg]
  refine Summable.of_nonneg_of_le (fun _ => (dec_pos _).le) (fun v => ?_) (h1.mul_left (ℓ ^ 4)⁻¹)
  rw [triPoint_smul ℓ]
  exact dec_smul_le hℓ hℓ1 _

/-- `sup_x ∑_p (1 + |x - p|²)⁻²` over the lattice of spacing `ℓ` is at most this. -/
noncomputable def Kl (ℓ : ℝ) : ℝ := 81 * ∑' v : ℤ × ℤ, dec (triPoint ℓ v)

lemma Kl_nonneg (ℓ : ℝ) : 0 ≤ Kl ℓ :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ => (dec_pos _).le)

lemma exists_fdom (hℓ : 0 < ℓ) (x : Plane) : ∃ q : ℤ × ℤ, x - triPoint ℓ q ∈ fdom ℓ :=
  ⟨_, (mem_fdom_iff hℓ x _).mpr rfl⟩

lemma fdom_coord (hℓ : 0 < ℓ) {z : Plane} (hz : z ∈ fdom ℓ) :
    ∀ i, 0 ≤ z i ∧ z i < 2 * ℓ := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  have h5 : 0 < √3 := by positivity
  have h6 : √3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h7 : 0 ≤ z 1 / √3 := by positivity
  have h8 : z 1 / √3 < ℓ / 2 := by rw [div_lt_iff₀ h5]; linarith
  intro i
  fin_cases i
  · change 0 ≤ z 0 ∧ z 0 < 2 * ℓ
    constructor <;> linarith
  · change 0 ≤ z 1 ∧ z 1 < 2 * ℓ
    constructor <;> nlinarith

lemma fdom_norm (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) {z : Plane} (hz : z ∈ fdom ℓ) : ‖z‖ ≤ 2 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  have h5 : 0 < √3 := by positivity
  have hs : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h6 : √3 ≤ 1.74 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h7 : 0 ≤ z 1 / √3 := by positivity
  have h8 : z 1 / √3 < ℓ / 2 := by rw [div_lt_iff₀ h5]; linarith
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [norm_sq_coord]
  have a0 : 0 ≤ z 0 := by linarith
  have a1 : z 0 ≤ 3 / 2 := by linarith
  have a2 : z 1 ≤ 0.87 := by nlinarith
  nlinarith

lemma lat_sum_le (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (x : Plane) :
    Summable (fun p : ℤ × ℤ => dec (x - triPoint ℓ p)) ∧
      ∑' p : ℤ × ℤ, dec (x - triPoint ℓ p) ≤ Kl ℓ := by
  obtain ⟨q, hq⟩ := exists_fdom hℓ x
  have h1 := fdom_norm hℓ hℓ1 hq
  have hle : ∀ p, dec (x - triPoint ℓ p) ≤ 81 * dec (triPoint ℓ (q - p)) := by
    intro p
    rw [← triPoint_sub]
    set r := x - triPoint ℓ q with hr
    set v := triPoint ℓ q - triPoint ℓ p with hv
    have e : x - triPoint ℓ p = v + r := by rw [hr, hv]; abel
    have h2 : ‖(1 / 2 : ℝ) • r‖ ≤ 1 := by
      rw [norm_smul]; norm_num; linarith
    have h3 : dec (v + r) ≤ 9 * dec (v + (1 / 2 : ℝ) • r) := by
      refine dec_near ?_
      have : v + r - (v + (1 / 2 : ℝ) • r) = (1 / 2 : ℝ) • r := by
        rw [add_sub_add_left_eq_sub]
        nth_rewrite 1 [← one_smul ℝ r]
        rw [← sub_smul]; norm_num
      rwa [this]
    have h4 : dec (v + (1 / 2 : ℝ) • r) ≤ 9 * dec v := dec_near (by rwa [add_sub_cancel_left])
    rw [e]; linarith
  have hs := (summable_dec_tri hℓ hℓ1).mul_left 81
  have hs' : Summable fun p : ℤ × ℤ => 81 * dec (triPoint ℓ (q - p)) :=
    (Equiv.subLeft q).summable_iff.mpr hs
  have h2 := Summable.of_nonneg_of_le (fun p => (dec_pos _).le) hle hs'
  refine ⟨h2, (h2.tsum_le_tsum hle hs').trans (le_of_eq ?_)⟩
  rw [tsum_mul_left]
  unfold Kl
  congr 1
  exact (Equiv.subLeft q).tsum_eq fun v => dec (triPoint ℓ v)

/-- The attraction by the lattice points outside a set of sites. -/
noncomputable def latOut (ℓ : ℝ) (T : Finset (ℤ × ℤ)) (x : Plane) : ℝ≥0∞ :=
  ∑' p : {p : ℤ × ℤ // p ∉ T}, ENNReal.ofReal (dc3 (x - triPoint ℓ p.1))

lemma latOut_le (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) {T : Finset (ℤ × ℤ)} {z : Plane} {s m : ℝ} (hm : 0 ≤ m)
    (hT : ∀ p ∉ T, triPoint ℓ p ∉ square z s) (x : Plane) :
    latOut ℓ T x ≤ wgt z s m x * ENNReal.ofReal (Kl ℓ) := by
  obtain ⟨h1, h2⟩ := lat_sum_le hℓ hℓ1 x
  unfold latOut
  calc _ ≤ ∑' p : {p : ℤ × ℤ // p ∉ T}, wgt z s m x * ENNReal.ofReal (dec (x - triPoint ℓ p.1)) :=
        ENNReal.tsum_le_tsum fun p => dc3_le_wgt hm (hT p.1 p.2)
    _ = wgt z s m x * ∑' p : {p : ℤ × ℤ // p ∉ T}, ENNReal.ofReal (dec (x - triPoint ℓ p.1)) :=
        ENNReal.tsum_mul_left
    _ ≤ wgt z s m x * ∑' p : ℤ × ℤ, ENNReal.ofReal (dec (x - triPoint ℓ p)) :=
        mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective
          (f := (Subtype.val : {p : ℤ × ℤ // p ∉ T} → ℤ × ℤ)) Subtype.val_injective
          fun p => ENNReal.ofReal (dec (x - triPoint ℓ p))) _
    _ ≤ _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (dec_pos _).le) h1]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal h2) _

lemma measurable_latOut (ℓ : ℝ) (T : Finset (ℤ × ℤ)) : Measurable (latOut ℓ T) :=
  Measurable.tsum fun p => (measurable_dc3.comp (measurable_id.sub_const _)).ennreal_ofReal

/-- The expected interaction with the frozen points is `O(L^{3/2})`. -/
theorem latOut_small (hG : IsGibbs β μ P) (hP : Stationary P) (hβ : 0 < β) (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L → ∀ T : Finset (ℤ × ℤ),
      (∀ p ∉ T, triPoint ℓ p ∉ square 0 L) →
      ∫⁻ S, ∫⁻ x in square 0 L, latOut ℓ T x ∂S.meas ∂P ≤ ENNReal.ofReal (K * (L * √L)) := by
  have hd := density_ne_top hG hP hβ
  have hK := Kl_nonneg ℓ
  refine ⟨5 * Kl ℓ * (density P).toReal, by positivity, fun L hL T hT => ?_⟩
  have h0 : 0 ≤ L * √L := by positivity
  have h1 := campbell_wgt hP (g := fun _ _ => ENNReal.ofReal (Kl ℓ)) measurable_const
    (fun _ _ _ => rfl) (by
      simp only [setLIntegral_const]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd) hL
  refine (lintegral_mono fun S => lintegral_mono fun x =>
    latOut_le hℓ hℓ1 (Real.sqrt_nonneg L) hT x).trans (h1.trans (le_of_eq ?_))
  simp only [setLIntegral_const]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change ENNReal.ofReal (Kl ℓ) * density P * _ = _
  rw [← ENNReal.ofReal_toReal hd, ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  congr 1; ring

end LJ.Local
