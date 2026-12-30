import LJLow.GibbsB
import LJLocal.GibbsErr
import LJLow.Press

/-!
# Gibbs states for general exponents: the attraction across the boundary of a square
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace LJ.Low.GB

open LJ LJ.Local LJ.LowStatement

variable {m n β μ : ℝ} {P : Measure Config}

theorem density_ne_top (hn : 2 < n) (hm : n < m) (hG : GibbsState m n β μ P) (hP : Stationary P) (hβ : 0 < β) : density P ≠ ⊤ := by
  have := hP.prob
  obtain ⟨s, hs, hs1, hM⟩ := second_moment hn hm hG hP hβ
  set M := ∫⁻ S, S.meas (Local.square 0 s) ^ 2 ∂P with hMd
  set I := (Finset.Icc (0 : ℤ) ⌊1 / s⌋ ×ˢ Finset.Icc (0 : ℤ) ⌊1 / s⌋ : Finset (ℤ × ℤ)) with hI
  refine ne_top_of_le_ne_top (b := ∑ _r : I, (1 + M)) (ENNReal.sum_ne_top.mpr fun _ _ => by finiteness) ?_
  calc density P ≤ ∫⁻ S, ∑ r : I, (1 + gridN s S r.1 ^ 2) ∂P := by
        refine lintegral_mono fun S => ?_
        refine (measure_mono (unit_square_cover hs)).trans ((measure_iUnion_le _).trans ?_)
        rw [tsum_fintype]
        refine Finset.sum_le_sum fun r _ => ?_
        have := ennreal_mul_le 1 (gridN s S r.1)
        rwa [one_mul, one_pow] at this
    _ = ∑ r : I, ∫⁻ S, (1 + gridN s S r.1 ^ 2) ∂P :=
        lintegral_finsetSum _ fun r _ => measurable_const.add ((measurable_gridN s r.1).pow_const 2)
    _ = _ := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [lintegral_add_left measurable_const, lintegral_gridN_sq hP, lintegral_const, measure_univ, mul_one]

/-- `∑_{y ∈ S} (1 + |x - y|)^{-q}`. -/
noncomputable def decQ (q : ℝ) (S : Config) (x : Plane) : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (dcy q (x - y)) ∂S.meas

lemma measurable_decQ (q : ℝ) : Measurable (Function.uncurry (decQ q)) := by
  refine Config.measurable_lintegral (α := Config × Plane) (c := Prod.fst) (f := fun p y => ENNReal.ofReal (dcy q (p.2 - y))) measurable_fst ?_
  exact ((measurable_dcy q).comp ((measurable_snd.comp measurable_fst).sub measurable_snd)).ennreal_ofReal

lemma decQ_shift (q : ℝ) (S : Config) (z x : Plane) : decQ q (S.shift z) (x + z) = decQ q S x := by
  unfold decQ
  rw [S.meas_shift]
  refine lintegral_congr fun y => ?_
  rw [add_sub_add_right_eq_sub]

theorem pairs_ne_top (hn : 2 < n) (hm : n < m) (hG : GibbsState m n β μ P) (hP : Stationary P) (hβ : 0 < β) {q : ℝ} (hq : 2 < q) :
    ∫⁻ S, ∫⁻ x in Local.square 0 1, decQ q S x ∂S.meas ∂P ≠ ⊤ := by
  have := hP.prob
  obtain ⟨s, hs, hs1, hM⟩ := second_moment hn hm hG hP hβ
  set M := ∫⁻ S, S.meas (Local.square 0 s) ^ 2 ∂P with hMd
  set I := (Finset.Icc (0 : ℤ) ⌊1 / s⌋ ×ˢ Finset.Icc (0 : ℤ) ⌊1 / s⌋ : Finset (ℤ × ℤ)) with hI
  have hΨ := gPsi_ne_top hq hs (by linarith : s ≤ 1)
  obtain ⟨c, hc⟩ : ∃ c, c = ENNReal.ofReal (2 ^ q) := ⟨_, rfl⟩
  have hct : c ≠ ⊤ := by rw [hc]; exact ENNReal.ofReal_ne_top
  have hcell : ∀ (S : Config) (i : ℤ × ℤ), ∫⁻ x in Local.square (s • intPt i) s, decQ q S x ∂S.meas ≤
      ∑' r, c * psi q s (i - r) * (gridN s S i ^ 2 + gridN s S r ^ 2) := by
    intro S i
    have h1 : ∀ x ∈ Local.square (s • intPt i) s, decQ q S x ≤ ∑' r, c * psi q s (i - r) * gridN s S r := by
      intro x hx
      refine lintegral_le_grid S.meas hs fun r y hy => ?_
      unfold psi
      rw [hc, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (dcy_near (by linarith) ?_)
      have e : x - y - s • intPt (i - r) = (x - s • intPt i) - (y - s • intPt r) := by rw [intPt_sub, smul_sub]; abel
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      linarith [mem_square_norm hx, mem_square_norm hy]
    refine (setLIntegral_mono measurable_const h1).trans ?_
    rw [setLIntegral_const, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun r => ?_
    rw [mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [mul_comm]; exact ennreal_mul_le _ _
  have hE : ∀ i, ∫⁻ S, ∑' r, c * psi q s (i - r) * (gridN s S i ^ 2 + gridN s S r ^ 2) ∂P = c * gPsi q s * (M + M) := by
    intro i
    have hm' : ∀ r, Measurable fun S : Config => gridN s S i ^ 2 + gridN s S r ^ 2 := fun r =>
      ((measurable_gridN s i).pow_const 2).add ((measurable_gridN s r).pow_const 2)
    rw [lintegral_tsum fun r => ((hm' r).const_mul _).aemeasurable]
    have h1 : ∀ r, ∫⁻ S, c * psi q s (i - r) * (gridN s S i ^ 2 + gridN s S r ^ 2) ∂P = c * psi q s (i - r) * (M + M) := fun r => by
      rw [lintegral_const_mul _ (hm' r), lintegral_add_left ((measurable_gridN s i).pow_const 2), lintegral_gridN_sq hP, lintegral_gridN_sq hP]
    simp only [h1]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    congr 2
    exact (Equiv.subLeft i).tsum_eq (psi q s)
  refine ne_top_of_le_ne_top (b := ∑ _i : I, c * gPsi q s * (M + M)) (ENNReal.sum_ne_top.mpr fun _ _ => by finiteness) ?_
  calc _ ≤ ∫⁻ S, ∑ i : I, ∑' r, c * psi q s (i.1 - r) * (gridN s S i.1 ^ 2 + gridN s S r ^ 2) ∂P := by
        refine lintegral_mono fun S => ?_
        refine (lintegral_mono_set (unit_square_cover hs)).trans ((lintegral_iUnion_le _ _).trans ?_)
        rw [tsum_fintype]
        exact Finset.sum_le_sum fun i _ => hcell S i.1
    _ = ∑ i : I, ∫⁻ S, ∑' r, c * psi q s (i.1 - r) * (gridN s S i.1 ^ 2 + gridN s S r ^ 2) ∂P := by
        refine lintegral_finsetSum _ fun i _ => Measurable.tsum fun r => ?_
        exact (((measurable_gridN s i.1).pow_const 2).add ((measurable_gridN s r).pow_const 2)).const_mul _
    _ = _ := Finset.sum_congr rfl fun i _ => hE i.1

/-! ### The attraction -/

/-- The weight of a point: `w` far from the boundary, `1` near the boundary. -/
noncomputable def wgt (w : ℝ≥0∞) (L : ℝ) (x : Plane) : ℝ≥0∞ := w + (innerSq 0 L √L)ᶜ.indicator (fun _ => 1) x

lemma measurable_wgt (w : ℝ≥0∞) (L : ℝ) : Measurable (wgt w L) := by
  have h : Measurable ((innerSq 0 L √L)ᶜ.indicator fun _ : Plane => (1 : ℝ≥0∞)) := measurable_const.indicator (measurableSet_innerSq 0 L √L).compl
  exact h.const_add _

lemma campbell_wgt (hP : Stationary P) {g : Config → Plane → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) (hs : ∀ S z x, g (S.shift z) (x + z) = g S x)
    (hfin : ∫⁻ S, ∫⁻ x in Local.square 0 1, g S x ∂S.meas ∂P ≠ ⊤) (w : ℝ≥0∞) {L : ℝ} (hL : 0 ≤ L) :
    ∫⁻ S, ∫⁻ x in Local.square 0 L, wgt w L x * g S x ∂S.meas ∂P ≤
      (∫⁻ S, ∫⁻ x in Local.square 0 1, g S x ∂S.meas ∂P) * (w * ENNReal.ofReal (L ^ 2) + ENNReal.ofReal (4 * (L * √L))) := by
  have hΛ := measurableSet_square 0 L
  have hI : MeasurableSet (innerSq 0 L √L) := measurableSet_square _ _
  have hgS : ∀ S, Measurable (g S) := fun S => hg.comp measurable_prodMk_left
  have e : ∀ S : Config, ∫⁻ x in Local.square 0 L, wgt w L x * g S x ∂S.meas =
      w * ∫⁻ x in Local.square 0 L, g S x ∂S.meas + ∫⁻ x in (innerSq 0 L √L)ᶜ ∩ Local.square 0 L, g S x ∂S.meas := by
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
  have hm' : Measurable fun S : Config => ∫⁻ x in Local.square 0 L, g S x ∂S.meas := Config.measurable_setLIntegral measurable_id hg hΛ
  simp only [e]
  rw [lintegral_add_left (hm'.const_mul _), lintegral_const_mul _ hm', campbell_eq hP hg hs hfin hΛ, campbell_eq hP hg hs hfin (hI.compl.inter hΛ),
    volume_square _ hL]
  have h1 := volume_strip hL
  have h2 : (innerSq 0 L √L)ᶜ ∩ Local.square 0 L = Local.square 0 L \ innerSq 0 L √L := by rw [inter_comm, ← sdiff_eq]
  rw [h2, mul_add]
  refine add_le_add (le_of_eq (by ring)) (mul_le_mul_right h1 _)

/-- An upper bound for the attraction between the points inside and outside the square. -/
noncomputable def attr (D n L : ℝ) (S : Config) : ℝ≥0∞ := ∫⁻ x in Local.square 0 L, nbr D n (S.out (Local.square 0 L)) x ∂S.meas

lemma measurable_attr (D n L : ℝ) : Measurable (attr D n L) := by
  refine Config.measurable_setLIntegral measurable_id ?_ (measurableSet_square 0 L)
  exact (measurable_nbr D n).comp (((Config.measurable_out (measurableSet_square 0 L)).comp measurable_fst).prodMk measurable_snd)

/-- The weight of the interior points. -/
noncomputable def wL (n L : ℝ) : ℝ := (1 + √L) ^ (-(n - qn n))

lemma wL_pos (n L : ℝ) : 0 < wL n L := Real.rpow_pos_of_pos (by positivity) _

lemma dcy_le_wgt (hn : 2 < n) {L : ℝ} {x y : Plane} (hy : y ∉ Local.square 0 L) :
    ENNReal.ofReal (dcy n (x - y)) ≤ wgt (ENNReal.ofReal (wL n L)) L x * ENNReal.ofReal (dcy (qn n) (x - y)) := by
  unfold wgt
  by_cases hx : x ∈ innerSq 0 L √L
  · rw [indicator_of_notMem (by simpa using hx), add_zero, ← ENNReal.ofReal_mul (wL_pos n L).le]
    exact ENNReal.ofReal_le_ofReal (dcy_far (qn_lt hn).le (Real.sqrt_nonneg L) (le_norm_of_inner hx hy))
  · rw [indicator_of_mem (by simpa using hx), add_mul, one_mul]
    exact le_add_left (ENNReal.ofReal_le_ofReal (dcy_mono (qn_lt hn).le _))

lemma attr_le (hn : 2 < n) {D : ℝ} (hD : 0 < D) (L : ℝ) (S : Config) :
    attr D n L S ≤ ENNReal.ofReal D * ∫⁻ x in Local.square 0 L, wgt (ENNReal.ofReal (wL n L)) L x * decQ (qn n) S x ∂S.meas := by
  unfold attr
  have hdS : Measurable (decQ (qn n) S) := (measurable_decQ _).comp measurable_prodMk_left
  have hmu : Measurable fun x => wgt (ENNReal.ofReal (wL n L)) L x * decQ (qn n) S x := (measurable_wgt _ _).mul hdS
  rw [← lintegral_const_mul _ hmu]
  refine lintegral_mono fun x => ?_
  unfold nbr decQ
  have hd : ∀ x : Plane, Measurable fun y => ENNReal.ofReal (dcy (qn n) (x - y)) := fun x =>
    ((measurable_dcy _).comp (measurable_const.sub measurable_id)).ennreal_ofReal
  rw [S.meas_out (measurableSet_square 0 L), ← lintegral_const_mul _ (hd x), ← lintegral_const_mul _ ((hd x).const_mul _)]
  refine (setLIntegral_mono' (measurableSet_square 0 L).compl fun y hy => ?_).trans (setLIntegral_le_lintegral _ _)
  rw [ENNReal.ofReal_mul hD.le]
  exact mul_le_mul_right (dcy_le_wgt hn hy) _

/-- The expected attraction across the boundary. -/
theorem attr_small (hn : 2 < n) (hm : n < m) (hG : GibbsState m n β μ P) (hP : Stationary P) (hβ : 0 < β) {D : ℝ} (hD : 0 < D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 0 ≤ L → ∫⁻ S, attr D n L S ∂P ≤ ENNReal.ofReal (K * (wL n L * L ^ 2 + 4 * (L * √L))) := by
  set c := ∫⁻ S, ∫⁻ x in Local.square 0 1, decQ (qn n) S x ∂S.meas ∂P with hc
  have hct : c ≠ ⊤ := pairs_ne_top hn hm hG hP hβ (qn_gt hn)
  refine ⟨D * c.toReal, by positivity, fun L hL => ?_⟩
  have hm' : Measurable fun S : Config => ∫⁻ x in Local.square 0 L, wgt (ENNReal.ofReal (wL n L)) L x * decQ (qn n) S x ∂S.meas := by
    refine Config.measurable_setLIntegral measurable_id ?_ (measurableSet_square 0 L)
    exact ((measurable_wgt _ _).comp measurable_snd).mul (measurable_decQ _)
  have hw := wL_pos n L
  calc ∫⁻ S, attr D n L S ∂P ≤ ∫⁻ S, ENNReal.ofReal D * ∫⁻ x in Local.square 0 L, wgt (ENNReal.ofReal (wL n L)) L x * decQ (qn n) S x ∂S.meas ∂P :=
        lintegral_mono (attr_le hn hD L)
    _ = ENNReal.ofReal D * ∫⁻ S, ∫⁻ x in Local.square 0 L, wgt (ENNReal.ofReal (wL n L)) L x * decQ (qn n) S x ∂S.meas ∂P := lintegral_const_mul _ hm'
    _ ≤ ENNReal.ofReal D * (c * (ENNReal.ofReal (wL n L) * ENNReal.ofReal (L ^ 2) + ENNReal.ofReal (4 * (L * √L)))) :=
        mul_le_mul_right (campbell_wgt hP (measurable_decQ _) (decQ_shift _) hct _ hL) _
    _ = _ := by
        rw [← ENNReal.ofReal_mul hw.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        nth_rewrite 1 [← ENNReal.ofReal_toReal hct]
        rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul hD.le, mul_assoc]

lemma attr_add (D n : ℝ) (S : Config) {L : ℝ} {N : ℕ} {x : Fin N → Plane} (hxi : Function.Injective x) (hx : ∀ i, x i ∈ Local.square 0 L) :
    attr D n L ((S.out (Local.square 0 L)).add x) = ∑ i, nbr D n (S.out (Local.square 0 L)) (x i) := by
  unfold attr
  rw [Config.out_add hx]
  exact S.setLIntegral_add (measurableSet_square 0 L) hxi hx _

/-- The bound for the attraction is `o(L²)`. -/
lemma attr_rate (hn : 2 < n) : Tendsto (fun L : ℝ => (wL n L * L ^ 2 + 4 * (L * √L)) / L ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℝ => wL n L) atTop (𝓝 0) := by
    have h2 : Tendsto (fun L : ℝ => 1 + √L) atTop atTop := tendsto_atTop_add_const_left _ _ Real.tendsto_sqrt_atTop
    exact (tendsto_rpow_neg_atTop (show 0 < n - qn n by linarith [qn_lt hn])).comp h2
  have h3 : Tendsto (fun L : ℝ => 4 * (√L)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (4 : ℝ)
    rwa [mul_zero] at this
  have h4 := h1.add h3
  rw [add_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have h5 : 0 < √L := Real.sqrt_pos.mpr hL
  have h6 : L = √L * √L := (Real.mul_self_sqrt hL.le).symm
  rw [add_div, mul_div_assoc, div_self (by positivity), mul_one]
  congr 1
  rw [eq_div_iff (by positivity), inv_eq_one_div]
  field_simp
  rw [pow_two (√L), Real.mul_self_sqrt hL.le] 

end LJ.Low.GB