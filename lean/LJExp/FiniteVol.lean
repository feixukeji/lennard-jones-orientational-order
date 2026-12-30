import LJExp.Weights
import LJExp.Moment

/-!
# Finite volume Gibbs distributions

The conditional distributions `gk Λ ξ` are consistent (`gk_gk`).  The distribution `free L` in the
square `box L` with free boundary condition satisfies the DLR equations in every square inside
`box L`, and all moment bounds for the counts hold for it, uniformly in `L`.  In a fixed square
`box j` every such law is at most a constant times the reference measure `mQ (box j)`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace LJ.Exp

open LJ LJ.Local

variable {m n β μ : ℝ} {P : Measure Config}

lemma lintegral_mQ_mono_set {Λ Δ : Set Plane} (h : Λ ⊆ Δ) {F : Config → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ T, F T ∂mQ Λ ≤ ∫⁻ T, F T ∂mQ Δ := by
  rw [lintegral_mQ hF, lintegral_mQ hF]
  refine ENNReal.tsum_le_tsum fun N => mul_le_mul_right ?_ _
  exact lintegral_mono_set (pi_mono fun _ _ => h)

lemma Tf_ne_top_of_nb (hn : 0 ≤ n) {ξ : Config} (h : ∀ a, nb n ξ a ≠ ⊤) (i : ℤ × ℤ) :
    Tf n ξ i ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h (intPt i)))
    (Tf_le_nb hn ξ (x := intPt i) fun k => ⟨le_rfl, by linarith⟩)

lemma nb_ne_top_of_Tf0 (hn : 0 ≤ n) {ξ : Config} (h : Tf n ξ 0 ≠ ⊤) (a : Plane) : nb n ξ a ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h))
    ((nb_le_Tf hn ξ (mem_cell_idx a)).trans (mul_le_mul_right (Tf_le_Tf_zero hn ξ _) _))

lemma Tf_mono (n : ℝ) {S T : Config} (h : S.1 ⊆ T.1) (i : ℤ × ℤ) : Tf n S i ≤ Tf n T i := by
  refine ENNReal.tsum_le_tsum fun j => mul_le_mul_right ?_ _
  unfold cnt
  rw [S.meas_apply (measurableSet_cell j), T.meas_apply (measurableSet_cell j)]
  exact measure_mono (inter_subset_inter_right _ h)

/-- The normalising integral in a bounded set is finite. -/
lemma zq_ne_top (hn : 2 < n) (hm : n < m) (hβ : 0 ≤ β) (μ : ℝ) {Λ : Set Plane} {L : ℕ}
    (hL : Λ ⊆ box L) {ξ : Config} (hξ : ∀ a, nb n ξ a ≠ ⊤) : zq m n β μ Λ ξ ≠ ⊤ := by
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hT := Tf_ne_top_of_nb hn0 hξ 0
  obtain ⟨C, hC, h⟩ := partG_box_le hn hm L (Tf n ξ 0).toReal |μ| ENNReal.toReal_nonneg (abs_nonneg μ)
  have h1 := h β μ hβ le_rfl ξ (le_of_eq (ENNReal.ofReal_toReal hT).symm)
  have h2 : zq m n β μ (box L) ξ ≠ ⊤ :=
    (zq_ne_top_iff hn hm β μ (measurableSet_box L) ξ).mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)
  exact ne_top_of_le_ne_top h2 (lintegral_mQ_mono_set hL (measurable_gw' m n β μ ξ))

lemma one_le_zq (hn : 2 < n) (hm : n < m) (β μ : ℝ) {Λ : Set Plane} (hΛ : MeasurableSet Λ)
    (ξ : Config) : 1 ≤ zq m n β μ Λ ξ := by
  have h0 : ENNReal.ofReal (Real.exp (-(volume Λ).toReal)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have h := partG_ge m n β μ Λ ξ
  rw [partG_eq hn hm β μ hΛ] at h
  calc (1 : ℝ≥0∞) = (ENNReal.ofReal (Real.exp (-(volume Λ).toReal)))⁻¹ *
        ENNReal.ofReal (Real.exp (-(volume Λ).toReal)) :=
        (ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top).symm
    _ ≤ (ENNReal.ofReal (Real.exp (-(volume Λ).toReal)))⁻¹ *
        (ENNReal.ofReal (Real.exp (-(volume Λ).toReal)) * zq m n β μ Λ ξ) := mul_le_mul_right h _
    _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_mul]

lemma jn_out {ξ : Config} {Λ : Set Plane} (hξ : Disjoint ξ.1 Λ) {N : ℕ} {y : Fin N → Plane}
    (hy : ∀ i, y i ∈ Λ) : (jn ξ (cf y)).out Λ = ξ := by
  apply Config.ext'
  change (range y ∪ ξ.1) \ Λ = ξ.1
  ext z
  constructor
  · rintro ⟨⟨i, rfl⟩ | h, h2⟩
    · exact absurd (hy i) h2
    · exact h
  · exact fun h => ⟨Or.inr h, fun h2 => disjoint_left.mp hξ h h2⟩

/-- Almost sure properties under the conditional distributions. -/
lemma ae_gk (m n β μ : ℝ) {Λ : Set Plane} (hΛ : MeasurableSet Λ) (ξ : Config) {p : Config → Prop}
    (hp : MeasurableSet {S | p S})
    (h : ∀ (N : ℕ) (x : Fin N → Plane), Function.Injective x → (∀ i, x i ∈ Λ) → p (jn ξ (cf x))) :
    ∀ᵐ S ∂gk m n β μ Λ ξ, p S := by
  have hm1 : Measurable ({S | p S}ᶜ.indicator (1 : Config → ℝ≥0∞)) := measurable_one.indicator hp.compl
  have h1 := lintegral_gk m n β μ Λ ξ hm1
  rw [lintegral_indicator_one hp.compl] at h1
  have h2 : ∫⁻ T, gw m n β μ ξ T * {S | p S}ᶜ.indicator (1 : Config → ℝ≥0∞) (jn ξ T) ∂mQ Λ =
      ∫⁻ _, 0 ∂mQ Λ := by
    refine lintegral_mQ_congr hΛ ((measurable_gw' m n β μ ξ).mul (hm1.comp (measurable_jn' ξ)))
      measurable_const fun N x hx hxΛ => ?_
    rw [indicator_of_notMem (not_not.mpr (h N x hx hxΛ)), mul_zero]
  rw [h2, lintegral_zero, mul_zero] at h1
  exact h1

/-- The conditional distributions are consistent. -/
theorem gk_gk (hn : 2 < n) (hm : n < m) (hβ : 0 ≤ β) (μ : ℝ) {Λ Δ : Set Plane}
    (hΛ : MeasurableSet Λ) (hΔ : MeasurableSet Δ) (hΛΔ : Λ ⊆ Δ) {L : ℕ} (hL : Λ ⊆ box L)
    {ξ : Config} (hξ : ∀ a, nb n ξ a ≠ ⊤) (hd : Disjoint ξ.1 Δ) {f : Config → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ S, f S ∂gk m n β μ Δ ξ = ∫⁻ S, ∫⁻ S', f S' ∂gk m n β μ Λ (S.out Λ) ∂gk m n β μ Δ ξ := by
  set G : Config → ℝ≥0∞ := fun S => ∫⁻ S', f S' ∂gk m n β μ Λ (S.out Λ) with hG
  have hGm : Measurable G := (measurable_lintegral_gk m n β μ Λ hf).comp (Config.measurable_out hΛ)
  have hw := measurable_gw' m n β μ ξ
  have hj := measurable_jn' ξ
  rw [lintegral_gk _ _ _ _ _ _ hf, lintegral_gk _ _ _ _ _ _ hGm]
  congr 1
  have e : Δ = (Δ \ Λ) ∪ Λ := (diff_union_of_subset hΛΔ).symm
  have hΔΛ := hΔ.diff hΛ
  have hF1 : Measurable fun T => gw m n β μ ξ T * f (jn ξ T) := hw.mul (hf.comp hj)
  have hF2 : Measurable fun T => gw m n β μ ξ T * G (jn ξ T) := hw.mul (hGm.comp hj)
  rw [e, lintegral_mQ_union hΔΛ hΛ disjoint_sdiff_left hF1,
    lintegral_mQ_union hΔΛ hΛ disjoint_sdiff_left hF2]
  refine lintegral_mQ_congr hΔΛ
    (Measurable.lintegral_prod_right' (f := fun q : Config × Config =>
      gw m n β μ ξ (jn q.1 q.2) * f (jn ξ (jn q.1 q.2))) (hF1.comp measurable_jn))
    (Measurable.lintegral_prod_right' (f := fun q : Config × Config =>
      gw m n β μ ξ (jn q.1 q.2) * G (jn ξ (jn q.1 q.2))) (hF2.comp measurable_jn))
    fun M x hx hxΔ => ?_
  set ζ := jn ξ (cf x) with hζ
  have hxξ : ∀ i, x i ∉ ξ.1 := fun i h => disjoint_left.mp hd h (hxΔ i).1
  have hζnb : ∀ a, nb n ζ a ≠ ⊤ := fun a => nb_jn_ne_top (hξ a) x
  have hζΛ : Disjoint ζ.1 Λ := by
    rw [disjoint_left]
    rintro z (⟨i, rfl⟩ | h) h2
    · exact (hxΔ i).2 h2
    · exact disjoint_left.mp hd h (hΛΔ h2)
  have hz0 := zq_ne_zero hn hm β μ hΛ ζ
  have hz1 := zq_ne_top hn hm hβ μ hL hζnb
  have hwζ := measurable_gw' m n β μ ζ
  have hjζ := measurable_jn' ζ
  have hjx := measurable_jn' (cf x)
  have hchain : ∀ (N : ℕ) (y : Fin N → Plane), Function.Injective y → (∀ i, y i ∈ Λ) →
      gw m n β μ ξ (jn (cf x) (cf y)) = gw m n β μ ξ (cf x) * gw m n β μ ζ (cf y) :=
    fun N y hy hyΛ => gw_jn hn hm β μ hξ hx hxξ hy fun i j h => (hxΔ i).2 (h ▸ hyΛ j)
  have h1 : ∫⁻ T, gw m n β μ ξ (jn (cf x) T) * f (jn ξ (jn (cf x) T)) ∂mQ Λ =
      gw m n β μ ξ (cf x) * ∫⁻ T, gw m n β μ ζ T * f (jn ζ T) ∂mQ Λ := by
    have hg1 : Measurable fun T => gw m n β μ ζ T * f (jn ζ T) := hwζ.mul (hf.comp hjζ)
    rw [← lintegral_const_mul _ hg1]
    refine lintegral_mQ_congr hΛ (hF1.comp hjx) (hg1.const_mul _)
      fun N y hy hyΛ => ?_
    rw [hchain N y hy hyΛ, ← jn_assoc, mul_assoc]
  have h2 : ∫⁻ T, gw m n β μ ξ (jn (cf x) T) * G (jn ξ (jn (cf x) T)) ∂mQ Λ =
      gw m n β μ ξ (cf x) * (zq m n β μ Λ ζ * ∫⁻ S', f S' ∂gk m n β μ Λ ζ) := by
    unfold zq
    rw [← lintegral_mul_const _ hwζ, ← lintegral_const_mul _ (hwζ.mul_const _)]
    refine lintegral_mQ_congr hΛ (hF2.comp hjx) ((hwζ.mul_const _).const_mul _) fun N y hy hyΛ => ?_
    rw [hchain N y hy hyΛ, ← jn_assoc, mul_assoc, hG]
    simp only
    rw [← hζ, jn_out hζΛ hyΛ]
  rw [h1, h2, lintegral_gk _ _ _ _ _ _ hf, ← mul_assoc (zq m n β μ Λ ζ), ENNReal.mul_inv_cancel hz0 hz1,
    one_mul]

/-- The DLR equation in terms of the conditional distributions. -/
lemma dlrAt_iff (hn : 2 < n) (hm : n < m) (z : Plane) (s : ℝ) : DLRat m n β μ P z s ↔
    ∀ f : Config → ℝ≥0∞, Measurable f →
      ∫⁻ S, f S ∂P = ∫⁻ S, ∫⁻ S', f S' ∂gk m n β μ (Local.square z s) (S.out (Local.square z s)) ∂P := by
  refine forall_congr' fun f => forall_congr' fun hf => ?_
  simp only [dlr_eq hn hm β μ (measurableSet_square z s) _ hf]

/-! ### The free boundary condition -/

lemma nb_emp (n : ℝ) (a : Plane) : nb n emp a = 0 := by
  unfold nb
  rw [Config.lintegral_meas]
  have : IsEmpty (emp.1) := ⟨fun y => y.2⟩
  exact tsum_empty

/-- The grand canonical distribution in `box L` with free boundary condition. -/
noncomputable def free (m n β μ : ℝ) (L : ℕ) : Measure Config := gk m n β μ (box L) emp

lemma free_prob (hn : 2 < n) (hm : n < m) (hβ : 0 ≤ β) (μ : ℝ) (L : ℕ) :
    IsProbabilityMeasure (free m n β μ L) :=
  ⟨gk_univ m n β μ (box L) emp (zq_ne_zero hn hm β μ (measurableSet_box L) emp)
    (zq_ne_top hn hm hβ μ (Subset.refl (box L)) fun a => by rw [nb_emp]; exact ENNReal.zero_ne_top)⟩

lemma free_dlr (hn : 2 < n) (hm : n < m) (hβ : 0 ≤ β) (μ : ℝ) {L : ℕ} {z : Plane} {s : ℝ}
    (h : Local.square z s ⊆ box L) : DLRat m n β μ (free m n β μ L) z s :=
  (dlrAt_iff hn hm z s).mpr fun _ hf => gk_gk hn hm hβ μ (measurableSet_square z s)
    (measurableSet_box L) h h (fun a => by rw [nb_emp]; exact ENNReal.zero_ne_top)
    (empty_disjoint _) hf

lemma cell_subset_box {L : ℕ} {i : ℤ × ℤ} (h : i ∈ boxR L) : cell i ⊆ box L := fun x hx => by
  rw [mem_box, mem_cell_iff.mp hx]; exact h

/-- The free distributions satisfy the hypotheses of the moment bounds. -/
theorem free_isLocal (hn : 2 < n) (hm : n < m) (hβ : 0 ≤ β) (μ : ℝ) (L : ℕ) :
    IsLocal m n β μ (free m n β μ L) := by
  have hn0 : (0 : ℝ) ≤ n := by linarith
  refine ⟨free_prob hn hm hβ μ L, fun i => ?_, fun i => ?_⟩
  · refine ae_gk m n β μ (measurableSet_box L) emp
      ((measurable_Tf n i (measurableSet_singleton ⊤)).compl) fun N x _ _ => ?_
    exact Tf_ne_top_of_nb hn0 (fun a => nb_jn_ne_top (by rw [nb_emp]; exact ENNReal.zero_ne_top) x) i
  · by_cases h : i ∈ boxR L
    · exact Or.inr (free_dlr hn hm hβ μ (cell_subset_box h))
    · left
      refine ae_gk m n β μ (measurableSet_box L) emp (measurable_cnt i (measurableSet_singleton 0))
        fun N x _ hx => ?_
      unfold cnt
      rw [Config.meas_apply _ (measurableSet_cell i)]
      have : cell i ∩ (jn emp (cf x)).1 = ∅ := by
        rw [emp_jn, ← disjoint_iff_inter_eq_empty, disjoint_right]
        rintro _ ⟨k, rfl⟩ hk
        have := mem_box.mp (hx k)
        rw [mem_cell_iff.mp hk] at this
        exact h this
      rw [this, measure_empty]

/-! ### Domination by the reference measure -/

/-- The Boltzmann factor in a square is bounded in terms of the exterior count. -/
lemma gw_le_box (hn : 2 < n) (hm : n < m) (hβ : 0 ≤ β) (μ : ℝ) (L : ℕ) : ∃ κ : ℝ, 0 < κ ∧
    ∀ ξ : Config, Tf n ξ 0 ≠ ⊤ → ∀ (N : ℕ) (x : Fin N → Plane), Function.Injective x →
      (∀ k, x k ∈ box L) →
      gw m n β μ ξ (cf x) ≤ ENNReal.ofReal (Real.exp (β * (κ * (1 + (Tf n ξ 0).toReal ^ 2)))) := by
  classical
  obtain ⟨A, κ, hA, hκ, h⟩ := energy_Um hn hm μ L
  refine ⟨κ, hκ, fun ξ hξ N x hxi hx => ?_⟩
  rw [gw_cf hn hm β μ ξ hxi]
  refine (h ξ hξ N x hxi hx β hβ).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have h1 : 0 ≤ ∑ i, ∑ j, if i = j then 0 else hh m (dist (x i) (x j)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact le_rfl
      · unfold hh; positivity
  have h2 : 0 ≤ β * (A * ∑ i, ∑ j, if i = j then 0 else hh m (dist (x i) (x j))) := by positivity
  linarith

/-- In `box j` the law is at most a constant times the reference measure. -/
theorem domination (hn : 2 < n) (hm : n < m) (hβ : 0 < β) (μ : ℝ) (j : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure Config, IsLocal m n β μ P →
      DLRat m n β μ P (intPt (-(j : ℤ), -(j : ℤ))) (2 * j + 1) → ∀ A : Set Config, MeasurableSet A →
        P ((fun S : Config => S.inn (box j)) ⁻¹' A) ≤ ENNReal.ofReal C * mQ (box j) A := by
  obtain ⟨κ, hκ, hw⟩ := gw_le_box hn hm hβ.le μ j
  obtain ⟨C, hC, hexp⟩ := exp_sqL hn hm hβ μ (κ := β * κ) (by positivity)
  refine ⟨Real.exp (β * κ) * C, by positivity, fun P hP hd A hA => ?_⟩
  have hB := measurableSet_box j
  have hAm : MeasurableSet ((fun S : Config => S.inn (box j)) ⁻¹' A) := Config.measurable_inn hB hA
  have hfm : Measurable (((fun S : Config => S.inn (box j)) ⁻¹' A).indicator (1 : Config → ℝ≥0∞)) :=
    measurable_one.indicator hAm
  have h1 := (dlrAt_iff hn hm _ _).mp hd _ hfm
  rw [lintegral_indicator_one hAm] at h1
  rw [h1]
  have hpt : ∀ᵐ S ∂P, ∫⁻ S', ((fun S : Config => S.inn (box j)) ⁻¹' A).indicator (1 : Config → ℝ≥0∞) S'
      ∂gk m n β μ (box j) (S.out (box j)) ≤ ENNReal.ofReal (Real.exp (β * κ)) *
        ENNReal.ofReal (Real.exp (β * κ * (Tf n S 0).toReal ^ 2)) * mQ (box j) A := by
    filter_upwards [hP.tf 0] with S hS
    set ξ := S.out (box j) with hξ
    have hTle : Tf n ξ 0 ≤ Tf n S 0 := Tf_mono n diff_subset 0
    have hTξ : Tf n ξ 0 ≠ ⊤ := ne_top_of_le_ne_top hS hTle
    have hz : (zq m n β μ (box j) ξ)⁻¹ ≤ 1 := by
      rw [ENNReal.inv_le_one]; exact one_le_zq hn hm β μ hB ξ
    rw [lintegral_gk _ _ _ _ _ _ hfm]
    refine (mul_le_of_le_one_left zero_le hz).trans ?_
    rw [← lintegral_indicator_one hA, ← lintegral_const_mul _ (measurable_one.indicator hA)]
    refine lintegral_mQ_mono hB ((measurable_gw' m n β μ ξ).mul (hfm.comp (measurable_jn' ξ)))
      ((measurable_one.indicator hA).const_mul _) fun N x hxi hx => ?_
    have hinn : (jn ξ (cf x)).inn (box j) = cf x := Config.ext' (Config.inn_add hx)
    refine mul_le_mul' ((hw ξ hTξ N x hxi hx).trans ?_) (le_of_eq ?_)
    · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have h2 : (Tf n ξ 0).toReal ^ 2 ≤ (Tf n S 0).toReal ^ 2 :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hS hTle) 2
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ β * κ by positivity)
      linarith
    · by_cases h : cf x ∈ A
      · rw [indicator_of_mem h, indicator_of_mem (by rw [mem_preimage, hinn]; exact h)]; rfl
      · rw [indicator_of_notMem h, indicator_of_notMem (by rw [mem_preimage, hinn]; exact h)]
  refine (lintegral_mono_ae hpt).trans ?_
  have hTm : Measurable fun S : Config =>
      ENNReal.ofReal (Real.exp (β * κ * (Tf n S 0).toReal ^ 2)) :=
    (((measurable_Tf n 0).ennreal_toReal.pow_const 2).const_mul _).exp.ennreal_ofReal
  rw [lintegral_mul_const _ (hTm.const_mul _), lintegral_const_mul _ hTm,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul_left (mul_le_mul_right (hexp P hP 0) _) _

end LJ.Exp
