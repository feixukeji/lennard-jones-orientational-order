import LJLocal.Perim
import LJLocal.Volume

/-!
# Convex containers: slices, erosion, squares and lattice points

Everything is derived from bounds for the two widths of a convex set by Fubini's theorem.
-/

open MeasureTheory Set
open scoped Real ENNReal

namespace LJ.Local

open LJ

/-! ### Slices -/

/-- The point with coordinate `x` along the axis `i` and `y` along the other one. -/
def pt (i : Fin 2) (x y : ℝ) : Plane := if i = 0 then !₂[x, y] else !₂[y, x]

/-- The unit vector of the axis `i`. -/
def dir (i : Fin 2) : Plane := pt i 1 0

lemma pt_self (i : Fin 2) (x y : ℝ) : pt i x y i = x := by fin_cases i <;> simp [pt]
lemma pt_other (i : Fin 2) (x y : ℝ) : pt i x y (1 - i) = y := by fin_cases i <;> simp [pt]

lemma pt_add (i : Fin 2) (x y s : ℝ) : pt i x y + s • dir i = pt i (x + s) y := by
  ext j; fin_cases i <;> fin_cases j <;> simp [pt, dir]

lemma pt_combo (i : Fin 2) (x x' y : ℝ) {a b : ℝ} (h : a + b = 1) :
    a • pt i x y + b • pt i x' y = pt i (a * x + b * x') y := by
  have h1 : a * y + b * y = y := by rw [← add_mul, h, one_mul]
  ext j; fin_cases i <;> fin_cases j <;> simp [pt, h1]

lemma eq_combo (u : Plane) : u = u 0 • dir 0 + u 1 • dir 1 := by
  ext j; fin_cases j <;> simp [pt, dir]

lemma continuous_mk : Continuous fun q : ℝ × ℝ => (!₂[q.1, q.2] : Plane) := by
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun j => ?_
  fin_cases j
  · exact continuous_fst
  · exact continuous_snd

lemma vol_slices (i : Fin 2) {B : Set Plane} (hB : MeasurableSet B) :
    volume B = ∫⁻ y, volume {x | pt i x y ∈ B} := by
  set B' : Set (ℝ × ℝ) := {q | (!₂[q.1, q.2] : Plane) ∈ B} with hB'
  have hm : MeasurableSet B' := continuous_mk.measurable hB
  have e : B = (fun z : Plane => (z 0, z 1)) ⁻¹' B' := by
    ext z
    simp only [hB', mem_preimage, mem_setOf_eq]
    have : (!₂[z 0, z 1] : Plane) = z := by ext j; fin_cases j <;> simp
    rw [this]
  have h1 : volume B = volume B' := by
    conv_lhs => rw [e]
    exact coord_measurePreserving.measure_preimage hm.nullMeasurableSet
  rw [h1, Measure.volume_eq_prod]
  fin_cases i
  · rw [Measure.prod_apply_symm hm]; rfl
  · rw [Measure.prod_apply hm]; rfl

lemma vol_le_of_dist {J : Set ℝ} {s : ℝ} (h : ∀ x ∈ J, ∀ y ∈ J, x < y → y - x ≤ s) (hs : 0 ≤ s) :
    volume J ≤ ENNReal.ofReal s := by
  refine (Real.volume_le_diam J).trans (Metric.ediam_le_of_forall_dist_le fun x hx y hy => ?_)
  rw [Real.dist_eq]
  rcases lt_trichotomy x y with h1 | h1 | h1
  · rw [abs_sub_comm, abs_of_pos (by linarith)]; exact h x hx y hy h1
  · rw [h1, sub_self, abs_zero]; exact hs
  · rw [abs_of_pos (by linarith)]; exact h y hy x hx h1

/-- The points of an interval which leave it under a shift by `s`. -/
lemma slice_remove {I J : Set ℝ} (hI : I.OrdConnected) {s : ℝ}
    (hJ : ∀ x ∈ J, x ∈ I ∧ x + s ∉ I) : volume J ≤ ENNReal.ofReal |s| := by
  refine vol_le_of_dist (fun x hx y hy hxy => ?_) (abs_nonneg s)
  obtain ⟨x1, x2⟩ := hJ x hx
  obtain ⟨y1, y2⟩ := hJ y hy
  by_contra h
  have h := not_le.mp h
  rcases le_total 0 s with h0 | h0
  · rw [abs_of_nonneg h0] at h
    exact x2 (hI.out x1 y1 ⟨by linarith, by linarith⟩)
  · rw [abs_of_nonpos h0] at h
    exact y2 (hI.out x1 y1 ⟨by linarith, by linarith⟩)

/-- Thickening an interval. -/
lemma slice_thick {I J : Set ℝ} (hI : I.OrdConnected) {h : ℝ} (hh : 0 ≤ h)
    (hJ : ∀ x ∈ J, ∃ u, |u| ≤ h ∧ x + u ∈ I) : volume J ≤ volume I + ENNReal.ofReal (2 * h) := by
  set J1 := {x | x ∉ I ∧ ∃ u, 0 < u ∧ u ≤ h ∧ x + u ∈ I} with hJ1
  set J2 := {x | x ∉ I ∧ ∃ u, 0 < u ∧ u ≤ h ∧ x - u ∈ I} with hJ2
  have hsub : J ⊆ I ∪ (J1 ∪ J2) := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := hJ x hx
    by_cases hxI : x ∈ I
    · exact Or.inl hxI
    · obtain ⟨u1, u2⟩ := abs_le.mp hu
      rcases lt_trichotomy u 0 with h0 | h0 | h0
      · exact Or.inr (Or.inr ⟨hxI, -u, by linarith, by linarith, by rwa [sub_neg_eq_add]⟩)
      · rw [h0, add_zero] at hxu; exact absurd hxu hxI
      · exact Or.inr (Or.inl ⟨hxI, u, h0, u2, hxu⟩)
  have b1 : volume J1 ≤ ENNReal.ofReal h := by
    refine vol_le_of_dist (fun x hx y hy hxy => ?_) hh
    obtain ⟨-, u, u0, u1, hu⟩ := hx
    obtain ⟨y1, w, w0, w1, hw⟩ := hy
    by_contra hc
    exact y1 (hI.out hu hw ⟨by linarith [not_le.mp hc], by linarith⟩)
  have b2 : volume J2 ≤ ENNReal.ofReal h := by
    refine vol_le_of_dist (fun x hx y hy hxy => ?_) hh
    obtain ⟨x1, u, u0, u1, hu⟩ := hx
    obtain ⟨-, w, w0, w1, hw⟩ := hy
    by_contra hc
    exact x1 (hI.out hu hw ⟨by linarith, by linarith [not_le.mp hc]⟩)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine add_le_add le_rfl ((measure_union_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_)))
  rw [← ENNReal.ofReal_add hh hh]; congr 1; ring

section

variable {Λ : Set Plane}

lemma slice_ordConnected (hconv : Convex ℝ Λ) (i : Fin 2) (y : ℝ) :
    {x | pt i x y ∈ Λ}.OrdConnected := by
  refine Convex.ordConnected fun x hx x' hx' a b ha hb hab => ?_
  have := hconv hx hx' ha hb hab
  rw [pt_combo i x x' y hab] at this
  exact this

/-- `Λ` is wide at most `w i` in the direction of the axis `i`. -/
def Widths (Λ : Set Plane) (c w : Fin 2 → ℝ) : Prop := ∀ z ∈ Λ, ∀ i, c i ≤ z i ∧ z i ≤ c i + w i

lemma vol_remove (hconv : Convex ℝ Λ) {c w : Fin 2 → ℝ} (hw : Widths Λ c w)
    (i : Fin 2) (s : ℝ) {J : Set Plane} (hJm : MeasurableSet J)
    (hJ : ∀ z ∈ J, z ∈ Λ ∧ z + s • dir i ∉ Λ) :
    volume J ≤ ENNReal.ofReal (|s| * w (1 - i)) := by
  rw [vol_slices i hJm]
  have h1 : ∀ y, volume {x | pt i x y ∈ J} ≤
      (Icc (c (1 - i)) (c (1 - i) + w (1 - i))).indicator (fun _ => ENNReal.ofReal |s|) y := by
    intro y
    by_cases hy : y ∈ Icc (c (1 - i)) (c (1 - i) + w (1 - i))
    · rw [indicator_of_mem hy]
      refine slice_remove (slice_ordConnected hconv i y) fun x hx => ?_
      have := hJ _ hx
      rwa [pt_add] at this
    · rw [indicator_of_notMem hy]
      refine le_of_eq (measure_mono_null (fun x hx => hy ?_) measure_empty)
      have := hw _ (hJ _ hx).1 (1 - i)
      rwa [pt_other] at this
  refine (lintegral_mono h1).trans (le_of_eq ?_)
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    ← ENNReal.ofReal_mul (abs_nonneg s), add_sub_cancel_left]

/-- Thickening in the direction of an axis. -/
def thick (i : Fin 2) (h : ℝ) (Λ : Set Plane) : Set Plane := {z | ∃ u, |u| ≤ h ∧ z + u • dir i ∈ Λ}

lemma thick_eq (i : Fin 2) (h : ℝ) (Λ : Set Plane) :
    thick i h Λ = (fun q : ℝ × Plane => q.2 - q.1 • dir i) '' (Icc (-h) h ×ˢ Λ) := by
  ext z
  constructor
  · rintro ⟨u, hu, hz⟩
    exact ⟨(u, z + u • dir i), ⟨abs_le.mp hu, hz⟩, by simp⟩
  · rintro ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    exact ⟨u, abs_le.mpr hu, by simpa using hw⟩

lemma thick_compact (hc : IsCompact Λ) (i : Fin 2) (h : ℝ) : IsCompact (thick i h Λ) := by
  rw [thick_eq]
  exact (isCompact_Icc.prod hc).image (by fun_prop)

lemma thick_convex (hconv : Convex ℝ Λ) (i : Fin 2) (h : ℝ) : Convex ℝ (thick i h Λ) := by
  rintro z ⟨u, hu, hz⟩ z' ⟨u', hu', hz'⟩ a b ha hb hab
  refine ⟨a * u + b * u', ?_, ?_⟩
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    calc a * |u| + b * |u'| ≤ a * h + b * h :=
          add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hu' hb)
      _ = h := by rw [← add_mul, hab, one_mul]
  · have := hconv hz hz' ha hb hab
    have e : a • z + b • z' + (a * u + b * u') • dir i =
        a • (z + u • dir i) + b • (z' + u' • dir i) := by module
    rwa [e]

lemma vol_thick (hc : IsCompact Λ) (hconv : Convex ℝ Λ) {c w : Fin 2 → ℝ} (hw : Widths Λ c w)
    (i : Fin 2) {h : ℝ} (hh : 0 ≤ h) :
    volume (thick i h Λ) ≤ volume Λ + ENNReal.ofReal (2 * h * w (1 - i)) := by
  rw [vol_slices i (thick_compact hc i h).isClosed.measurableSet,
    vol_slices i hc.isClosed.measurableSet]
  set K := Icc (c (1 - i)) (c (1 - i) + w (1 - i)) with hK
  have h1 : ∀ y, volume {x | pt i x y ∈ thick i h Λ} ≤ volume {x | pt i x y ∈ Λ} +
      K.indicator (fun _ => ENNReal.ofReal (2 * h)) y := by
    intro y
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      refine slice_thick (slice_ordConnected hconv i y) hh fun x hx => ?_
      obtain ⟨u, hu, hz⟩ := hx
      rw [pt_add] at hz
      exact ⟨u, hu, hz⟩
    · rw [indicator_of_notMem hy, add_zero]
      refine (le_of_eq (measure_mono_null (fun x hx => hy ?_) measure_empty)).trans zero_le
      obtain ⟨u, hu, hz⟩ := hx
      rw [pt_add] at hz
      have := hw _ hz (1 - i)
      rwa [pt_other] at this
  refine (lintegral_mono h1).trans (le_of_eq ?_)
  rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Icc),
    lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by positivity), add_sub_cancel_left]

/-! ### Squares -/

lemma cells_of_vol {Λ2 : Set Plane} {B : ℝ} (hB : 0 ≤ B) (h : volume Λ2 ≤ ENNReal.ofReal B)
    (hsub : ∀ z ∈ Λ, cellSet (cellIdx (aLJ / 2) z) ⊆ Λ2) :
    ∃ M : Finset (ℤ × ℤ), (∀ z ∈ Λ, cellIdx (aLJ / 2) z ∈ M) ∧
      (M.card : ℝ) * (aLJ / 2) ^ 2 ≤ B := by
  classical
  have ha := aLJ_pos
  set S : Set (ℤ × ℤ) := cellIdx (aLJ / 2) '' Λ with hS
  have hbound : ∀ F : Finset (ℤ × ℤ), ↑F ⊆ S → (F.card : ℝ) * (aLJ / 2) ^ 2 ≤ B := by
    intro F hF
    have hd : Set.PairwiseDisjoint (↑F : Set (ℤ × ℤ)) cellSet := by
      intro k _ l _ hkl
      exact Set.disjoint_left.mpr fun z h1 h2 => hkl (h1.symm.trans h2)
    have h1 : ∑ k ∈ F, volume (cellSet k) ≤ ENNReal.ofReal B := by
      rw [← measure_biUnion_finset hd (fun k _ => measurableSet_cellSet k)]
      refine le_trans (measure_mono (Set.iUnion₂_subset fun k hk => ?_)) h
      obtain ⟨z, hz, rfl⟩ := hF hk
      exact hsub z hz
    simp only [volume_cellSet, Finset.sum_const, nsmul_eq_mul] at h1
    rwa [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff hB] at h1
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨F, hF, hFc⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊B / (aLJ / 2) ^ 2⌋₊ + 1)
    have h1 := hbound F hF
    rw [hFc, ← le_div_iff₀ (by positivity)] at h1
    push_cast at h1
    linarith [Nat.lt_floor_add_one (B / (aLJ / 2) ^ 2)]
  refine ⟨hfin.toFinset, fun z hz => ?_, hbound _ (by rw [hfin.coe_toFinset])⟩
  rw [hfin.mem_toFinset]
  exact ⟨z, hz, rfl⟩

/-- The number of squares of side `a/2` meeting a convex set. -/
theorem cells_convex (hc : IsCompact Λ) (hconv : Convex ℝ Λ) {c w : Fin 2 → ℝ}
    (hw : Widths Λ c w) (hw0 : ∀ i, 0 ≤ w i) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : volume Λ ≤ ENNReal.ofReal A) :
    ∃ M : Finset (ℤ × ℤ), (∀ z ∈ Λ, cellIdx (aLJ / 2) z ∈ M) ∧
      (M.card : ℝ) * (aLJ / 2) ^ 2 ≤ A + aLJ * (w 0 + w 1) + aLJ ^ 2 := by
  have ha := aLJ_pos
  have hh : (0 : ℝ) ≤ aLJ / 2 := by positivity
  set Λ1 := thick 0 (aLJ / 2) Λ with hΛ1
  have hw1 : Widths Λ1 (fun i => if i = 0 then c 0 - aLJ / 2 else c 1)
      (fun i => if i = 0 then w 0 + aLJ else w 1) := by
    rintro z ⟨u, hu, hz⟩ i
    obtain ⟨u1, u2⟩ := abs_le.mp hu
    have h0 := hw _ hz 0
    have h1 := hw _ hz 1
    have e0 : (z + u • dir 0) 0 = z 0 + u := by simp [dir, pt]
    have e1 : (z + u • dir 0) 1 = z 1 := by simp [dir, pt]
    rw [e0] at h0
    rw [e1] at h1
    fin_cases i
    · simp only [Fin.zero_eta, if_true]
      exact ⟨by linarith, by linarith⟩
    · simpa using h1
  have v1 := vol_thick hc hconv hw 0 hh
  have v2 := vol_thick (thick_compact hc 0 _) (thick_convex hconv 0 _) hw1 1 hh
  have e0 : (1 : Fin 2) - 0 = 1 := rfl
  have e1 : (1 : Fin 2) - 1 = 0 := rfl
  rw [e0] at v1
  rw [e1] at v2
  simp only [if_true] at v2
  have h0 := hw0 0
  have h1 := hw0 1
  refine cells_of_vol (Λ2 := thick 1 (aLJ / 2) Λ1) (by positivity) ?_ ?_
  · refine v2.trans ((add_le_add (v1.trans (add_le_add hA le_rfl)) le_rfl).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add hA0 (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    congr 1; ring
  · intro z hz y hy
    have hy' := Prod.mk.inj (hy : cellIdx (aLJ / 2) y = cellIdx (aLJ / 2) z)
    have hh' : 0 < aLJ / 2 := by positivity
    have d0 := abs_le_of_sq_le_sq (sq_sub_lt_of_floor hh' hy'.1.symm).le hh
    have d1 := abs_le_of_sq_le_sq (sq_sub_lt_of_floor hh' hy'.2.symm).le hh
    refine ⟨z 1 - y 1, d1, z 0 - y 0, d0, ?_⟩
    have e : y + (z 1 - y 1) • dir 1 + (z 0 - y 0) • dir 0 = z := by
      ext j; fin_cases j <;> simp [dir, pt]
    rwa [e]

/-! ### Erosion -/

/-- The points whose translates by `±s` along the axes are in `Λ`. -/
def erode (s : ℝ) (Λ : Set Plane) : Set Plane :=
  {z | ∀ i : Fin 2, z + s • dir i ∈ Λ ∧ z + (-s) • dir i ∈ Λ}

lemma erode_sub (hconv : Convex ℝ Λ) (s : ℝ) : erode s Λ ⊆ Λ := by
  intro z hz
  have h := hconv (hz 0).1 (hz 0).2 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have e : (1 / 2 : ℝ) • (z + s • dir 0) + (1 / 2 : ℝ) • (z + (-s) • dir 0) = z := by module
  rwa [e] at h

lemma erode_closed (hc : IsClosed Λ) (s : ℝ) : IsClosed (erode s Λ) := by
  have e : erode s Λ = ⋂ i : Fin 2, ((fun z : Plane => z + s • dir i) ⁻¹' Λ ∩
      (fun z : Plane => z + (-s) • dir i) ⁻¹' Λ) := by
    ext z; simp [erode]
  rw [e]
  exact isClosed_iInter fun i => (hc.preimage (by fun_prop)).inter (hc.preimage (by fun_prop))

lemma erode_convex (hconv : Convex ℝ Λ) (s : ℝ) : Convex ℝ (erode s Λ) := by
  intro z hz z' hz' a b ha hb hab i
  have h1 := hconv (hz i).1 (hz' i).1 ha hb hab
  have h2 := hconv (hz i).2 (hz' i).2 ha hb hab
  have e : ∀ r : ℝ, a • z + b • z' + r • dir i =
      a • (z + r • dir i) + b • (z' + r • dir i) := by
    intro r
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  exact ⟨by rw [e]; exact h1, by rw [e]; exact h2⟩

/-- Erosion by `s` removes at most twice `s` times the sum of the widths. -/
theorem vol_erode (hc : IsCompact Λ) (hconv : Convex ℝ Λ) {c w : Fin 2 → ℝ} (hw : Widths Λ c w)
    (hw0 : ∀ i, 0 ≤ w i) {s : ℝ} (hs : 0 ≤ s) :
    volume Λ ≤ volume (erode s Λ) + ENNReal.ofReal (2 * s * (w 0 + w 1)) := by
  have hm := hc.isClosed.measurableSet
  set J : Fin 2 → ℝ → Set Plane := fun i r => Λ \ ((fun z : Plane => z + r • dir i) ⁻¹' Λ) with hJ
  have hJm : ∀ i r, MeasurableSet (J i r) := fun i r =>
    hm.diff (hc.isClosed.preimage (by fun_prop)).measurableSet
  have hJv : ∀ i r, volume (J i r) ≤ ENNReal.ofReal (|r| * w (1 - i)) := fun i r =>
    vol_remove hconv hw i r (hJm i r) fun z hz => hz
  have hsub : Λ ⊆ erode s Λ ∪ ((J 0 s ∪ J 0 (-s)) ∪ (J 1 s ∪ J 1 (-s))) := by
    intro z hz
    by_contra h
    simp only [mem_union, not_or, hJ, mem_diff, not_and, not_not, mem_preimage] at h
    obtain ⟨h0, ⟨h1, h2⟩, h3, h4⟩ := h
    refine h0 fun i => ?_
    fin_cases i
    · exact ⟨h1 hz, h2 hz⟩
    · exact ⟨h3 hz, h4 hz⟩
  have h0 := hw0 0
  have h1 := hw0 1
  have a1 := hJv 0 s
  have a2 := hJv 0 (-s)
  have a3 := hJv 1 s
  have a4 := hJv 1 (-s)
  rw [show (1 : Fin 2) - 0 = 1 from rfl] at a1 a2
  rw [show (1 : Fin 2) - 1 = 0 from rfl] at a3 a4
  rw [abs_neg, abs_of_nonneg hs] at a2 a4
  rw [abs_of_nonneg hs] at a1 a3
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add a1 a2))
    ((measure_union_le _ _).trans (add_le_add a3 a4))).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

lemma erode_ball (hconv : Convex ℝ Λ) {r : ℝ} (hr : 0 < r) {z : Plane}
    (hz : z ∈ erode (2 * r) Λ) : Metric.closedBall z r ⊆ Λ := by
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  set u := y - z with hu
  have hc : ∀ i, |u i| ≤ r := by
    intro i
    have h1 : ‖u i‖ ≤ ‖u‖ := PiLp.norm_apply_le u i
    rw [Real.norm_eq_abs] at h1
    exact h1.trans hy
  have seg : ∀ i, z + (2 * u i) • dir i ∈ Λ := by
    intro i
    obtain ⟨h1, h2⟩ := abs_le.mp (hc i)
    have h := hconv (hz i).1 (hz i).2 (a := (r + u i) / (2 * r)) (b := (r - u i) / (2 * r))
      (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
      (by field_simp; ring)
    have e : ((r + u i) / (2 * r)) • (z + (2 * r) • dir i) +
        ((r - u i) / (2 * r)) • (z + (-(2 * r)) • dir i) = z + (2 * u i) • dir i := by
      have e1 : (r + u i) / (2 * r) = 1 / 2 + u i / (2 * r) := by field_simp
      have e2 : (r - u i) / (2 * r) = 1 / 2 - u i / (2 * r) := by field_simp
      have e3 : 2 * u i = u i / (2 * r) * (2 * (2 * r)) := by field_simp
      rw [e1, e2, e3]; module
    rwa [e] at h
  have h := hconv (seg 0) (seg 1) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have e : (1 / 2 : ℝ) • (z + (2 * u 0) • dir 0) + (1 / 2 : ℝ) • (z + (2 * u 1) • dir 1) = y := by
    have e1 : y = z + (u 0 • dir 0 + u 1 • dir 1) := by rw [← eq_combo u, hu]; abel
    rw [e1]; module
  rwa [e] at h

end

/-! ### Translates of a lattice -/

lemma finite_lattice {ℓ : ℝ} (hℓ : 0 < ℓ) {A : Set Plane} (hA : Bornology.IsBounded A) (τ : Plane) :
    {p : ℤ × ℤ | triPoint ℓ p + τ ∈ A}.Finite := by
  obtain ⟨K, hK⟩ := hA.exists_norm_le
  set B := (K + ‖τ‖) / ℓ with hB
  set m : ℤ := ⌈2 * B ^ 2⌉ with hm
  refine (Set.toFinite (Set.Icc (-m) m ×ˢ Set.Icc (-m) m)).subset fun p hp => ?_
  have h1 : ‖triPoint ℓ p‖ ≤ K + ‖τ‖ := by
    have h2 := norm_sub_le (triPoint ℓ p + τ) τ
    rw [add_sub_cancel_right] at h2
    linarith [hK _ hp]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [norm_triPoint_sq] at h2
  have h3 := hexNat_ge_half p
  have h4 : (OAI.SharpPlanar.hexNat p : ℝ) ≤ B ^ 2 := by
    rw [hB, div_pow, le_div_iff₀ (by positivity)]; linarith
  have h5 : 2 * B ^ 2 ≤ m := Int.le_ceil _
  have key : ∀ z : ℤ, (z : ℝ) ^ 2 ≤ 2 * B ^ 2 → z ∈ Set.Icc (-m) m := by
    intro z hz
    have h6 : z ^ 2 ≤ m := by exact_mod_cast hz.trans h5
    constructor <;> nlinarith
  exact ⟨key p.1 (by nlinarith [sq_nonneg (p.2 : ℝ)]), key p.2 (by nlinarith [sq_nonneg (p.1 : ℝ)])⟩

/-- A fundamental domain of the lattice. -/
def fdom (ℓ : ℝ) : Set Plane :=
  {z | (0 ≤ z 1 ∧ z 1 < √3 / 2 * ℓ) ∧ 0 ≤ z 0 - z 1 / √3 ∧ z 0 - z 1 / √3 < ℓ}

lemma measurableSet_fdom (ℓ : ℝ) : MeasurableSet (fdom ℓ) := by
  have c0 : Measurable fun v : Plane => v 0 := (PiLp.continuous_apply 2 _ 0).measurable
  have c1 : Measurable fun v : Plane => v 1 := (PiLp.continuous_apply 2 _ 1).measurable
  have c2 : Measurable fun v : Plane => v 0 - v 1 / √3 := c0.sub (c1.div_const _)
  exact ((measurableSet_le measurable_const c1).inter (measurableSet_lt c1 measurable_const)).inter
    ((measurableSet_le measurable_const c2).inter (measurableSet_lt c2 measurable_const))

lemma volume_fdom {ℓ : ℝ} (hℓ : 0 < ℓ) : volume (fdom ℓ) ≤ ENNReal.ofReal (√3 / 2 * ℓ ^ 2) := by
  rw [vol_slices 0 (measurableSet_fdom ℓ)]
  have h1 : ∀ y, volume {x | pt 0 x y ∈ fdom ℓ} ≤
      (Ico 0 (√3 / 2 * ℓ)).indicator (fun _ => ENNReal.ofReal ℓ) y := by
    intro y
    by_cases hy : y ∈ Ico 0 (√3 / 2 * ℓ)
    · rw [indicator_of_mem hy]
      refine vol_le_of_dist (fun x hx x' hx' _ => ?_) hℓ.le
      have h1 := hx.2
      have h2 := hx'.2
      have e : ∀ x, pt 0 x y 0 = x ∧ pt 0 x y 1 = y := fun x => by simp [pt]
      rw [(e _).1, (e _).2] at h1 h2
      linarith
    · rw [indicator_of_notMem hy]
      refine le_of_eq (measure_mono_null (fun x hx => hy ?_) measure_empty)
      have h1 := hx.1
      have e : pt 0 x y 1 = y := by simp [pt]
      rwa [e] at h1
  refine (lintegral_mono h1).trans (le_of_eq ?_)
  rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico,
    ← ENNReal.ofReal_mul hℓ.le]
  congr 1; ring

lemma mem_fdom_iff {ℓ : ℝ} (hℓ : 0 < ℓ) (z : Plane) (p : ℤ × ℤ) :
    z - triPoint ℓ p ∈ fdom ℓ ↔
      p = (⌊(z 0 - z 1 / √3) / ℓ⌋, ⌊z 1 / (√3 / 2 * ℓ)⌋) := by
  have h3 : 0 < √3 := by positivity
  have hs : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have e1 : (z - triPoint ℓ p) 1 = z 1 - √3 / 2 * ℓ * p.2 := by
    rw [PiLp.sub_apply]; simp [triPoint]; ring
  have e0 : (z - triPoint ℓ p) 0 = z 0 - ℓ * (p.1 + p.2 / 2) := by
    rw [PiLp.sub_apply]; simp [triPoint]
  have e2 : z 0 - ℓ * (p.1 + p.2 / 2) - (z 1 - √3 / 2 * ℓ * p.2) / √3 =
      (z 0 - z 1 / √3) - ℓ * p.1 := by field_simp; ring
  have hq : 0 < √3 / 2 * ℓ := by positivity
  simp only [fdom, mem_setOf_eq, e0, e1, e2]
  have f1 : (p.2 = ⌊z 1 / (√3 / 2 * ℓ)⌋) ↔ (0 ≤ z 1 - √3 / 2 * ℓ * p.2 ∧
      z 1 - √3 / 2 * ℓ * p.2 < √3 / 2 * ℓ) := by
    rw [eq_comm, Int.floor_eq_iff, le_div_iff₀ hq, div_lt_iff₀ hq]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have f2 : (p.1 = ⌊(z 0 - z 1 / √3) / ℓ⌋) ↔ (0 ≤ (z 0 - z 1 / √3) - ℓ * p.1 ∧
      (z 0 - z 1 / √3) - ℓ * p.1 < ℓ) := by
    rw [eq_comm, Int.floor_eq_iff, le_div_iff₀ hℓ, div_lt_iff₀ hℓ]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [← f1, ← f2, Prod.ext_iff, and_comm]

/-- Some translate of the lattice has at least the mean number of points in `A`. -/
theorem exists_translate {ℓ : ℝ} (hℓ : 0 < ℓ) {A : Set Plane} (hA : IsCompact A) {N : ℕ}
    (hN : 1 ≤ N) (hv : ENNReal.ofReal (N * (√3 / 2 * ℓ ^ 2)) ≤ volume A) :
    ∃ τ : Plane, N ≤ {p : ℤ × ℤ | triPoint ℓ p + τ ∈ A}.ncard := by
  classical
  by_contra hcon
  have hcon : ∀ τ : Plane, {p : ℤ × ℤ | triPoint ℓ p + τ ∈ A}.ncard < N := fun τ => by
    by_contra h; exact hcon ⟨τ, not_lt.mp h⟩
  have hAm := hA.isClosed.measurableSet
  have hDm := measurableSet_fdom ℓ
  set iA : Plane → ℝ≥0∞ := A.indicator 1 with hiA
  set iD : Plane → ℝ≥0∞ := (fdom ℓ).indicator 1 with hiD
  have mA : Measurable iA := measurable_one.indicator hAm
  have mD : Measurable iD := measurable_one.indicator hDm
  have h1 : ∀ z, iA z = ∑' p : ℤ × ℤ, iA z * iD (z - triPoint ℓ p) := by
    intro z
    rw [ENNReal.tsum_mul_left, tsum_eq_single (⌊(z 0 - z 1 / √3) / ℓ⌋, ⌊z 1 / (√3 / 2 * ℓ)⌋)]
    · rw [hiD, indicator_of_mem ((mem_fdom_iff hℓ z _).mpr rfl), Pi.one_apply, mul_one]
    · intro p hp
      exact indicator_of_notMem (fun h => hp ((mem_fdom_iff hℓ z p).mp h)) _
  have m1 : ∀ p : ℤ × ℤ, Measurable fun z => iA z * iD (z - triPoint ℓ p) := fun p =>
    mA.mul (mD.comp (measurable_id.sub_const _))
  have m2 : ∀ p : ℤ × ℤ, Measurable fun z => iA (z + triPoint ℓ p) * iD z := fun p =>
    (mA.comp (measurable_id.add_const _)).mul mD
  have h2 : volume A = ∫⁻ z, ∑' p : ℤ × ℤ, iA (z + triPoint ℓ p) * iD z := by
    rw [← lintegral_indicator_one hAm, lintegral_congr h1,
      lintegral_tsum fun p => (m1 p).aemeasurable, lintegral_tsum fun p => (m2 p).aemeasurable]
    refine tsum_congr fun p => ?_
    rw [← lintegral_add_right_eq_self (fun z => iA z * iD (z - triPoint ℓ p)) (triPoint ℓ p)]
    simp only [add_sub_cancel_right]
  have h3 : ∀ z, ∑' p : ℤ × ℤ, iA (z + triPoint ℓ p) * iD z ≤ ((N - 1 : ℕ) : ℝ≥0∞) * iD z := by
    intro z
    rw [ENNReal.tsum_mul_right]
    refine mul_le_mul_left ?_ _
    have hf := finite_lattice hℓ hA.isBounded z
    have e : ∀ p, iA (z + triPoint ℓ p) = if p ∈ hf.toFinset then 1 else 0 := by
      intro p
      by_cases h : p ∈ hf.toFinset
      · rw [if_pos h]
        have h' : triPoint ℓ p + z ∈ A := hf.mem_toFinset.mp h
        rw [add_comm] at h'
        exact indicator_of_mem h' _
      · rw [if_neg h]
        refine indicator_of_notMem (fun h' => h (hf.mem_toFinset.mpr ?_)) _
        rw [mem_setOf_eq, add_comm]; exact h'
    rw [tsum_congr e, tsum_eq_sum (s := hf.toFinset) fun p hp => if_neg hp,
      Finset.sum_congr rfl fun p hp => if_pos hp, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h4 := hcon z
    rw [Set.ncard_eq_toFinset_card _ hf] at h4
    exact_mod_cast (show hf.toFinset.card ≤ N - 1 by omega)
  have h4 : volume A ≤ ENNReal.ofReal ((N - 1 : ℕ) * (√3 / 2 * ℓ ^ 2)) := by
    rw [h2]
    refine (lintegral_mono h3).trans ?_
    rw [lintegral_const_mul _ mD, lintegral_indicator_one hDm, ENNReal.ofReal_mul
      (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact mul_le_mul_right (volume_fdom hℓ) _
  have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hv.trans h4)
  have h6 : (0 : ℝ) < √3 / 2 * ℓ ^ 2 := by positivity
  have h7 := le_of_mul_le_mul_right h5 h6
  have h8 : N ≤ N - 1 := by exact_mod_cast h7
  omega

end LJ.Local
