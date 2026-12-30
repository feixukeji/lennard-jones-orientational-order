import LJLocal.GibbsErr
import LJLocal.CanonFrozen

/-!
# The part of the lattice in a square

Numbers of sites and energies of the part of `ℓ A₂` in a square of side `s`, up to errors
`O(s^{3/2})`.
-/

open MeasureTheory Filter Set
open scoped ENNReal

namespace LJ.Local

open LJ

variable {ℓ : ℝ}

/-! ### Counting -/

/-- The area of a cell of `ℓ A₂`. -/
noncomputable def cv (ℓ : ℝ) : ℝ := √3 / 2 * ℓ ^ 2

lemma cv_pos (hℓ : 0 < ℓ) : 0 < cv ℓ := by unfold cv; positivity

lemma volume_fdom_eq (hℓ : 0 < ℓ) : volume (fdom ℓ) = ENNReal.ofReal (cv ℓ) := by
  refine le_antisymm (volume_fdom hℓ) ?_
  rw [vol_slices 0 (measurableSet_fdom ℓ)]
  have h1 : ∀ y, (Ico 0 (√3 / 2 * ℓ)).indicator (fun _ => ENNReal.ofReal ℓ) y ≤
      volume {x | pt 0 x y ∈ fdom ℓ} := by
    intro y
    by_cases hy : y ∈ Ico 0 (√3 / 2 * ℓ)
    · rw [indicator_of_mem hy]
      have h2 : Ico (y / √3) (y / √3 + ℓ) ⊆ {x | pt 0 x y ∈ fdom ℓ} := by
        intro x hx
        have e0 : pt 0 x y 0 = x := by simp [pt]
        have e1 : pt 0 x y 1 = y := by simp [pt]
        refine ⟨?_, ?_⟩
        · rw [e1]; exact hy
        · rw [e0, e1]; constructor <;> linarith [hx.1, hx.2]
      refine le_trans (le_of_eq ?_) (measure_mono h2)
      rw [Real.volume_Ico]; congr 1; ring
    · rw [indicator_of_notMem hy]; exact zero_le
  refine le_trans (le_of_eq ?_) (lintegral_mono h1)
  rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico,
    ← ENNReal.ofReal_mul hℓ.le]
  congr 1; unfold cv; ring

open Classical in
/-- The sites in a square. -/
noncomputable def win (ℓ : ℝ) (z : Plane) (s : ℝ) : Finset (ℤ × ℤ) :=
  if h : {p : ℤ × ℤ | triPoint ℓ p ∈ square z s}.Finite then h.toFinset else ∅

lemma isBounded_square (z : Plane) (s : ℝ) : Bornology.IsBounded (square z s) :=
  Metric.isBounded_closedBall.subset (square_subset_ball z s)

lemma mem_win (hℓ : 0 < ℓ) {z : Plane} {s : ℝ} {p : ℤ × ℤ} :
    p ∈ win ℓ z s ↔ triPoint ℓ p ∈ square z s := by
  have h : {p : ℤ × ℤ | triPoint ℓ p ∈ square z s}.Finite := by
    have := finite_lattice hℓ (isBounded_square z s) 0
    simpa only [add_zero] using this
  unfold win
  rw [dif_pos h, h.mem_toFinset]; rfl

/-- The cell at `p`. -/
def cellAt (ℓ : ℝ) (p : ℤ × ℤ) : Set Plane := {x | x - triPoint ℓ p ∈ fdom ℓ}

lemma measurableSet_cellAt (ℓ : ℝ) (p : ℤ × ℤ) : MeasurableSet (cellAt ℓ p) :=
  (measurable_id.sub_const _) (measurableSet_fdom ℓ)

lemma volume_cellAt (hℓ : 0 < ℓ) (p : ℤ × ℤ) : volume (cellAt ℓ p) = ENNReal.ofReal (cv ℓ) := by
  rw [← volume_fdom_eq hℓ]
  exact (measurePreserving_sub_right volume (triPoint ℓ p)).measure_preimage
    (measurableSet_fdom ℓ).nullMeasurableSet

lemma volume_cells (hℓ : 0 < ℓ) (T : Finset (ℤ × ℤ)) :
    volume (⋃ p ∈ T, cellAt ℓ p) = ENNReal.ofReal (T.card * cv ℓ) := by
  rw [measure_biUnion_finset]
  · simp only [volume_cellAt hℓ, Finset.sum_const, nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · intro p _ q _ hpq
    refine disjoint_left.mpr fun x hx hy => hpq ?_
    rw [(mem_fdom_iff hℓ x p).mp hx, (mem_fdom_iff hℓ x q).mp hy]
  · exact fun p _ => measurableSet_cellAt ℓ p

lemma sub_coord {x : Plane} {p : ℤ × ℤ} (hℓ : 0 < ℓ) (h : x ∈ cellAt ℓ p) (i : Fin 2) :
    triPoint ℓ p i ≤ x i ∧ x i < triPoint ℓ p i + 2 * ℓ := by
  have h1 := fdom_coord hℓ h i
  have e : (x - triPoint ℓ p) i = x i - triPoint ℓ p i := rfl
  rw [e] at h1
  constructor <;> linarith [h1.1, h1.2]

lemma win_card_le (hℓ : 0 < ℓ) (z : Plane) {s : ℝ} (hs : 0 ≤ s) :
    ((win ℓ z s).card : ℝ) * cv ℓ ≤ (s + 2 * ℓ) ^ 2 := by
  have h1 : (⋃ p ∈ win ℓ z s, cellAt ℓ p) ⊆ square z (s + 2 * ℓ) := by
    refine iUnion₂_subset fun p hp x hx i => ?_
    have h2 := (mem_win hℓ).mp hp i
    have h3 := sub_coord hℓ hx i
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have h2 := measure_mono (μ := volume) h1
  rw [volume_cells hℓ, volume_square z (by linarith)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2

lemma win_card_ge (hℓ : 0 < ℓ) (z : Plane) {s : ℝ} (hs : 2 * ℓ ≤ s) :
    (s - 2 * ℓ) ^ 2 ≤ ((win ℓ z s).card : ℝ) * cv ℓ := by
  have h1 : square (z + dg (2 * ℓ)) (s - 2 * ℓ) ⊆ ⋃ p ∈ win ℓ z s, cellAt ℓ p := by
    intro x hx
    obtain ⟨p, hp⟩ := exists_fdom hℓ x
    refine mem_iUnion₂.mpr ⟨p, (mem_win hℓ).mpr fun i => ?_, hp⟩
    have h2 := hx i
    have h3 := sub_coord hℓ hp i
    have e : (z + dg (2 * ℓ)) i = z i + 2 * ℓ := by rw [PiLp.add_apply, dg_apply]
    rw [e] at h2
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have h2 := measure_mono (μ := volume) h1
  rw [volume_cells hℓ, volume_square _ (by linarith)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) (cv_pos hℓ).le)).mp h2

/-- The number of sites in a square. -/
lemma win_card (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (z : Plane) {s : ℝ} (hs : 0 ≤ s) :
    s ^ 2 - 4 * s ≤ ((win ℓ z s).card : ℝ) * cv ℓ ∧
      ((win ℓ z s).card : ℝ) * cv ℓ ≤ s ^ 2 + 4 * s + 4 := by
  constructor
  · rcases le_total (2 * ℓ) s with h | h
    · refine le_trans ?_ (win_card_ge hℓ z h)
      nlinarith [sq_nonneg ℓ]
    · have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (win ℓ z s).card) (cv_pos hℓ).le
      nlinarith
  · refine (win_card_le hℓ z hs).trans ?_
    nlinarith

/-! ### The boundary sum -/

/-- The total interaction between a set of sites and the other sites. -/
noncomputable def bdS (ℓ : ℝ) (T : Finset (ℤ × ℤ)) : ℝ :=
  ∑ q ∈ T, ∑' p : {p : ℤ × ℤ // p ∉ T}, V ‖triPoint ℓ q - triPoint ℓ p.1‖

lemma abs_V_dc3 {v : Plane} (hv : 0.88 ≤ ‖v‖) : |V ‖v‖| ≤ 25 * dc3 v := by
  unfold dc3
  set r := ‖v‖ with hr
  have hr0 : 0 < r := by linarith
  have e : V r = (r ^ 6)⁻¹ * ((r ^ 6)⁻¹ - 2) := by
    unfold V; rw [show r ^ 12 = (r ^ 6) ^ 2 by ring, ← inv_pow]; ring
  have h1 : (0.46 : ℝ) ≤ r ^ 6 := by
    calc (0.46 : ℝ) ≤ 0.88 ^ 6 := by norm_num
      _ ≤ r ^ 6 := pow_le_pow_left₀ (by norm_num) hv 6
  have h2 : 0 < (r ^ 6)⁻¹ := by positivity
  have h3 : (r ^ 6)⁻¹ ≤ 3 := by
    refine (inv_anti₀ (by norm_num) h1).trans ?_; norm_num
  have h4 : |(r ^ 6)⁻¹ - 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have h5 : (1 + r ^ 2) ^ 3 ≤ 12.5 * r ^ 6 := by
    have h6 : (0.7744 : ℝ) ≤ r ^ 2 := by
      calc (0.7744 : ℝ) = 0.88 ^ 2 := by norm_num
        _ ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hv 2
    have h7 : 1 + r ^ 2 ≤ 2.3 * r ^ 2 := by linarith
    calc (1 + r ^ 2) ^ 3 ≤ (2.3 * r ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) h7 3
      _ = 12.167 * r ^ 6 := by ring
      _ ≤ _ := by nlinarith [pow_pos hr0 6]
  have h6 : (r ^ 6)⁻¹ ≤ 12.5 * ((1 + r ^ 2) ^ 3)⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity)
      (by positivity)]
    linarith
  rw [e, abs_mul, abs_of_pos h2]
  calc (r ^ 6)⁻¹ * |(r ^ 6)⁻¹ - 2| ≤ (r ^ 6)⁻¹ * 2 := mul_le_mul_of_nonneg_left h4 h2.le
    _ ≤ _ := by linarith

lemma wgt_sum (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (z : Plane) {s : ℝ} (hs : 1 ≤ s) :
    ∑ q ∈ win ℓ z s, wgt z s (√s / 2) (triPoint ℓ q) ≤
      ENNReal.ofReal (50 / cv ℓ * (s * √s)) := by
  classical
  have hs0 : 0 ≤ s := by linarith
  have hq : √s ^ 2 = s := Real.sq_sqrt hs0
  have hq1 : 1 ≤ √s := Real.one_le_sqrt.mpr hs
  have hcv := cv_pos hℓ
  set I := win ℓ (z + dg (√s / 2)) (s - 2 * (√s / 2)) with hI
  have hIs : I ⊆ win ℓ z s := by
    intro q hq'
    rw [mem_win hℓ] at hq' ⊢
    exact innerSq_subset (by positivity) hq'
  have h1 : ∀ q ∈ win ℓ z s, wgt z s (√s / 2) (triPoint ℓ q) =
      ENNReal.ofReal (1 + (√s / 2) ^ 2)⁻¹ + if q ∈ win ℓ z s \ I then 1 else 0 := by
    intro q hq'
    unfold wgt
    congr 1
    by_cases h : q ∈ I
    · rw [indicator_of_notMem, if_neg (fun h' => (Finset.mem_sdiff.mp h').2 h)]
      simp only [mem_compl_iff, not_not]
      exact (mem_win hℓ).mp h
    · rw [indicator_of_mem, if_pos (Finset.mem_sdiff.mpr ⟨hq', h⟩)]
      exact fun h' => h ((mem_win hℓ).mpr h')
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.sdiff_subset, Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.card_sdiff_of_subset hIs, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (Nat.cast_nonneg _),
    Nat.cast_sub (Finset.card_le_card hIs)]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨-, u1⟩ := win_card hℓ hℓ1 z hs0
  have hs' : 0 ≤ s - 2 * (√s / 2) := by nlinarith
  obtain ⟨u2, -⟩ := win_card hℓ hℓ1 (z + dg (√s / 2)) hs'
  rw [← hI] at u2
  set A := ((win ℓ z s).card : ℝ) with hA
  set B := (I.card : ℝ) with hB
  rw [div_mul_eq_mul_div, le_div_iff₀ hcv, add_mul, sub_mul]
  have h2 : A * (1 + (√s / 2) ^ 2)⁻¹ * cv ℓ ≤ 36 * (s * √s) := by
    have e : A * (1 + (√s / 2) ^ 2)⁻¹ * cv ℓ = A * cv ℓ / (1 + s / 4) := by
      rw [div_pow, hq]; norm_num; field_simp
    rw [e, div_le_iff₀ (by linarith)]
    have h3 : s ^ 2 + 4 * s + 4 ≤ 9 * s ^ 2 := by nlinarith
    have h4 : 0 ≤ s * √s := by positivity
    have h5 : s * 1 ≤ s * √s := mul_le_mul_of_nonneg_left hq1 hs0
    nlinarith
  have h3 : A * cv ℓ - B * cv ℓ ≤ 14 * (s * √s) := by
    have h5 : s * 1 ≤ s * √s := mul_le_mul_of_nonneg_left hq1 hs0
    nlinarith
  linarith

lemma latOut_ne_top (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (T : Finset (ℤ × ℤ)) (x : Plane) :
    latOut ℓ T x ≠ ⊤ := by
  have h : latOut ℓ T x ≤ wgt 0 0 0 x * ENNReal.ofReal (Kl ℓ) := by
    refine latOut_le hℓ hℓ1 le_rfl (fun p _ h => ?_) x
    have := h 0
    linarith [this.1, this.2]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top) h
  unfold wgt
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ?_⟩
  by_cases hx : x ∈ (innerSq 0 0 0)ᶜ
  · rw [indicator_of_mem hx]; exact ENNReal.one_ne_top
  · rw [indicator_of_notMem hx]; exact ENNReal.zero_ne_top

/-- Interactions with the sites outside `T`, at distance at least `0.88`. -/
lemma abs_out_le (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (T : Finset (ℤ × ℤ)) {x : Plane}
    (hx : ∀ p ∉ T, 0.88 ≤ ‖x - triPoint ℓ p‖) :
    |∑' p : {p : ℤ × ℤ // p ∉ T}, V ‖x - triPoint ℓ p.1‖| ≤ 25 * (latOut ℓ T x).toReal := by
  have ht := latOut_ne_top hℓ hℓ1 T x
  unfold latOut at ht ⊢
  have hs : Summable fun p : {p : ℤ × ℤ // p ∉ T} => dc3 (x - triPoint ℓ p.1) :=
    (ENNReal.summable_toReal ht).congr fun p => ENNReal.toReal_ofReal (dc3_pos _).le
  rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top,
    tsum_congr fun p : {p : ℤ × ℤ // p ∉ T} => ENNReal.toReal_ofReal (dc3_pos (x - triPoint ℓ p.1)).le,
    ← tsum_mul_left, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded (hs.mul_left 25).hasSum fun p => by
    rw [Real.norm_eq_abs]; exact abs_V_dc3 (hx p.1 p.2)

lemma abs_bdS_le (hℓ : 0.88 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (z : Plane) {s : ℝ} (hs : 1 ≤ s) :
    |bdS ℓ (win ℓ z s)| ≤ 1250 * Kl ℓ / cv ℓ * (s * √s) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hK := Kl_nonneg ℓ
  have hcv := cv_pos hℓ0
  set T := win ℓ z s with hT
  have hne : ∀ x, latOut ℓ T x ≠ ⊤ := latOut_ne_top hℓ0 hℓ1 T
  have h1 : ∑ q ∈ T, latOut ℓ T (triPoint ℓ q) ≤
      ENNReal.ofReal (50 / cv ℓ * (s * √s) * Kl ℓ) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    refine le_trans ?_ (mul_le_mul_left (wgt_sum hℓ0 hℓ1 z hs) _)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun q _ => latOut_le hℓ0 hℓ1 (by positivity)
      (fun p hp h => hp ((mem_win hℓ0).mpr h)) _
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_sum fun q _ => hne _] at h2
  calc |bdS ℓ T| ≤ ∑ q ∈ T, |∑' p : {p : ℤ × ℤ // p ∉ T}, V ‖triPoint ℓ q - triPoint ℓ p.1‖| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ T, 25 * (latOut ℓ T (triPoint ℓ q)).toReal :=
        Finset.sum_le_sum fun q hq => abs_out_le hℓ0 hℓ1 T fun p hp =>
          triPoint_sep hℓ (fun h => hp (h ▸ hq))
    _ ≤ 25 * (50 / cv ℓ * (s * √s) * Kl ℓ) := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = _ := by ring

/-! ### Energies -/

variable {t : ℝ}

/-- The energy per particle of `ℓ A₂`. -/
noncomputable def eT (t : ℝ) : ℝ := eTri + |eTri| * (t - 1) ^ 2

lemma muT_sub_eT (t : ℝ) : muT t - eT t = 6 * |eTri| * (t ^ 2 - t) := by
  unfold muT eT
  have : eTri = -|eTri| := by rw [abs_of_neg eTri_neg, neg_neg]
  linear_combination -this

lemma tsum_V_site (ht : 1 ≤ t) (q : ℤ × ℤ) :
    Summable (fun p : ℤ × ℤ => V ‖triPoint (spc t) q - triPoint (spc t) p‖) ∧
      ∑' p : ℤ × ℤ, V ‖triPoint (spc t) q - triPoint (spc t) p‖ = 2 * eT t := by
  obtain ⟨h1, h2⟩ := tsum_V_spc ht
  simp only [triPoint_sub]
  exact ⟨(Equiv.subLeft q).summable_iff.mpr h1, ((Equiv.subLeft q).tsum_eq _).trans h2⟩

/-- The double sum of the energy over a set of sites. -/
lemma pair_sum_eq (ht : 1 ≤ t) (T : Finset (ℤ × ℤ)) :
    ∑ q ∈ T, ∑ p ∈ T, V ‖triPoint (spc t) q - triPoint (spc t) p‖ =
      2 * T.card * eT t - bdS (spc t) T := by
  unfold bdS
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  have h : ∀ q ∈ T, ∑ p ∈ T, V ‖triPoint (spc t) q - triPoint (spc t) p‖ +
      ∑' p : {p : ℤ × ℤ // p ∉ T}, V ‖triPoint (spc t) q - triPoint (spc t) p.1‖ = 2 * eT t := by
    intro q _
    obtain ⟨h1, h2⟩ := tsum_V_site ht q
    rw [← h2]
    exact h1.sum_add_tsum_subtype_compl T
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  ring

lemma frozenEnergy_sites (ht : 1 ≤ t) (T : Finset (ℤ × ℤ)) :
    frozenEnergy (spc t) T (fun s : T => triPoint (spc t) s.1) =
      T.card * eT t + bdS (spc t) T / 2 := by
  have h := pair_sum_eq ht T
  unfold frozenEnergy
  rw [Finset.sum_coe_sort T fun q => ∑ j : T, V ‖triPoint (spc t) q - triPoint (spc t) j.1‖,
    Finset.sum_congr rfl fun q _ => Finset.sum_coe_sort T fun p =>
      V ‖triPoint (spc t) q - triPoint (spc t) p‖,
    Finset.sum_coe_sort T fun q => ∑' p : {p : ℤ × ℤ // p ∉ T},
      V ‖triPoint (spc t) q - triPoint (spc t) p.1‖, h]
  change _ + bdS (spc t) T = _
  ring

lemma energy_sites (ht : 1 ≤ t) {T : Finset (ℤ × ℤ)} {N : ℕ} (e : Fin N ≃ T) :
    energy (fun i => triPoint (spc t) (e i).1) = T.card * eT t - bdS (spc t) T / 2 := by
  have h := pair_sum_eq ht T
  have h1 := sum_offdiag_eq_two_energy fun i => triPoint (spc t) (e i).1
  have h2 : ∑ i, ∑ j, (if i = j then (0 : ℝ) else
      V (dist (triPoint (spc t) (e i).1) (triPoint (spc t) (e j).1))) =
      ∑ q ∈ T, ∑ p ∈ T, V ‖triPoint (spc t) q - triPoint (spc t) p‖ := by
    rw [← Finset.sum_coe_sort T fun q => ∑ p ∈ T, V ‖triPoint (spc t) q - triPoint (spc t) p‖,
      ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort T fun p => V ‖triPoint (spc t) (e i).1 - triPoint (spc t) p‖,
      ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · rw [hij, sub_self, norm_zero, V_zero]
    · rw [dist_eq_norm]
  linarith

/-! ### The two windows -/

/-- The movable sites: those at distance less than `2ℓ` from the square of side `L`. -/
noncomputable def winS (ℓ L : ℝ) : Finset (ℤ × ℤ) := win ℓ (dg (-(2 * ℓ))) (L + 4 * ℓ)

/-- The sites in the square at distance at least `2ℓ` from its boundary. -/
noncomputable def winC (ℓ L : ℝ) : Finset (ℤ × ℤ) := win ℓ (dg (2 * ℓ)) (L - 4 * ℓ)

lemma mem_winS (hℓ : 0 < ℓ) {L : ℝ} {p : ℤ × ℤ} : p ∈ winS ℓ L ↔
    ∀ i, -(2 * ℓ) ≤ triPoint ℓ p i ∧ triPoint ℓ p i < L + 2 * ℓ := by
  unfold winS
  rw [mem_win hℓ]
  refine forall_congr' fun i => ?_
  rw [dg_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma mem_winC (hℓ : 0 < ℓ) {L : ℝ} {p : ℤ × ℤ} : p ∈ winC ℓ L ↔
    ∀ i, 2 * ℓ ≤ triPoint ℓ p i ∧ triPoint ℓ p i < L - 2 * ℓ := by
  unfold winC
  rw [mem_win hℓ]
  refine forall_congr' fun i => ?_
  rw [dg_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Counting and boundary terms for both windows. -/
lemma windows (hℓ : 0.88 ≤ ℓ) (hℓ1 : ℓ ≤ 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 5 ≤ L →
    L ^ 2 ≤ (winS ℓ L).card * cv ℓ ∧ (winS ℓ L).card * cv ℓ ≤ L ^ 2 + K * (L * √L) ∧
    (winC ℓ L).card * cv ℓ ≤ L ^ 2 ∧ L ^ 2 - K * (L * √L) ≤ (winC ℓ L).card * cv ℓ ∧
    |bdS ℓ (winS ℓ L)| ≤ K * (L * √L) ∧ |bdS ℓ (winC ℓ L)| ≤ K * (L * √L) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hK := Kl_nonneg ℓ
  have hcv := cv_pos hℓ0
  set M := 1250 * Kl ℓ / cv ℓ with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨4 * M + 24, by positivity, fun L hL => ?_⟩
  have hL0 : 0 ≤ L := by linarith
  have hq1 : 1 ≤ √L := Real.one_le_sqrt.mpr (by linarith)
  have hLL : L ≤ L * √L := le_mul_of_one_le_right hL0 hq1
  have hMX : 0 ≤ M * (L * √L) := by positivity
  have key : ∀ s, 1 ≤ s → s ≤ 2 * L → s * √s ≤ 4 * (L * √L) := by
    intro s hs hsL
    have h1 : √s ≤ 2 * √L := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hL0]; linarith
    calc s * √s ≤ (2 * L) * (2 * √L) := mul_le_mul hsL h1 (Real.sqrt_nonneg _) (by linarith)
      _ = _ := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := win_card_ge hℓ0 (dg (-(2 * ℓ))) (show 2 * ℓ ≤ L + 4 * ℓ by linarith)
    refine le_trans ?_ h
    nlinarith
  · have h := win_card_le hℓ0 (dg (-(2 * ℓ))) (show 0 ≤ L + 4 * ℓ by linarith)
    refine h.trans ?_
    nlinarith
  · have h := win_card_le hℓ0 (dg (2 * ℓ)) (show 0 ≤ L - 4 * ℓ by linarith)
    refine h.trans ?_
    nlinarith
  · have h := (win_card hℓ0 hℓ1 (dg (2 * ℓ)) (show 0 ≤ L - 4 * ℓ by linarith)).1
    refine le_trans ?_ h
    nlinarith
  · have h := abs_bdS_le hℓ hℓ1 (dg (-(2 * ℓ))) (show 1 ≤ L + 4 * ℓ by linarith)
    refine h.trans ?_
    have h1 := mul_le_mul_of_nonneg_left (key (L + 4 * ℓ) (by linarith) (by linarith)) hM0
    nlinarith
  · have h := abs_bdS_le hℓ hℓ1 (dg (2 * ℓ)) (show 1 ≤ L - 4 * ℓ by linarith)
    refine h.trans ?_
    have h1 := mul_le_mul_of_nonneg_left (key (L - 4 * ℓ) (by linarith) (by linarith)) hM0
    nlinarith

end LJ.Local
