import LJExp.FiniteVol
import LJExp.Extend

/-!
# Truncation of the exterior configuration

The conditional distribution in `Λ` changes little if the exterior configuration is replaced by its
part in a large square `box R`: the difference is at most `2 E(e^{β κ t N} - 1)`, where `t` is the
weighted number of points outside `box R` and `N` the number of points in `Λ` (`gk_trunc`).  The mean
of this bound tends to zero as `R → ∞`, uniformly in the law (`Hf_mean`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Exp

open LJ LJ.Local

variable {m n β μ : ℝ}

/-! ### The far field -/

/-- The weighted number of points outside `box R`. -/
noncomputable def tl (n : ℝ) (R : ℕ) (S : Config) : ℝ≥0∞ := Tf n (S.out (box R)) 0

lemma measurable_tl (n : ℝ) (R : ℕ) : Measurable (tl n R) :=
  (measurable_Tf n 0).comp (Config.measurable_out (measurableSet_box R))

lemma tl_le (n : ℝ) (R : ℕ) (S : Config) : tl n R S ≤ Tf n S 0 := Tf_mono n diff_subset 0

lemma cnt_out_box (S : Config) (R : ℕ) (r : ℤ × ℤ) :
    cnt (S.out (box R)) r = if r ∈ boxR R then 0 else cnt S r := by
  rw [cnt, S.meas_out (measurableSet_box R), Measure.restrict_apply (measurableSet_cell r)]
  by_cases h : r ∈ boxR R
  · rw [if_pos h, disjoint_iff_inter_eq_empty.mp, measure_empty]
    exact disjoint_compl_right_iff_subset.mpr (cell_subset_box h)
  · rw [if_neg h, inter_eq_left.mpr]
    · rfl
    · intro x hx hx2
      rw [mem_box, mem_cell_iff.mp hx] at hx2
      exact h hx2

lemma tl_eq (n : ℝ) (R : ℕ) (S : Config) :
    tl n R S = ∑' r, if r ∈ boxR R then 0 else kw n (0 - r) * cnt S r := by
  refine tsum_congr fun r => ?_
  rw [cnt_out_box]
  split_ifs
  · rw [mul_zero]
  · rfl

lemma monotone_boxR : Monotone boxR := by
  intro j k h r hr
  rw [boxR, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hr ⊢
  have : (j : ℤ) ≤ k := by exact_mod_cast h
  omega

lemma tendsto_boxR : Tendsto boxR atTop atTop := by
  refine tendsto_atTop_finset_of_monotone monotone_boxR fun r => ⟨r.1.natAbs + r.2.natAbs, ?_⟩
  rw [boxR, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  omega

/-- Tails of convergent sums. -/
lemma tendsto_tail {g : ℤ × ℤ → ℝ≥0∞} (hg : ∑' r, g r ≠ ⊤) :
    Tendsto (fun R : ℕ => ∑' r, if r ∈ boxR R then 0 else g r) atTop (𝓝 0) := by
  classical
  refine ((ENNReal.tendsto_tsum_compl_atTop_zero hg).comp tendsto_boxR).congr fun R => ?_
  change ∑' b : ({r | r ∉ boxR R} : Set (ℤ × ℤ)), g b = _
  rw [tsum_subtype]
  refine tsum_congr fun r => ?_
  by_cases h : r ∈ boxR R
  · rw [if_pos h, indicator_of_notMem (by simpa using h)]
  · rw [if_neg h, indicator_of_mem (by simpa using h)]

lemma tendsto_tl {S : Config} (h : Tf n S 0 ≠ ⊤) : Tendsto (fun R => tl n R S) atTop (𝓝 0) := by
  simp only [tl_eq]
  exact tendsto_tail h

lemma far_dist {j R : ℕ} (h : j + 1 ≤ R) {a y : Plane} (ha : a ∈ box j) (hy : y ∉ box R) :
    1 ≤ dist a y := by
  by_contra hlt
  rw [not_le] at hlt
  refine hy (mem_box'.mpr fun k => ?_)
  have h1 := abs_coord_le (a - y) k
  rw [← dist_eq_norm] at h1
  have e : (a - y) k = a k - y k := rfl
  rw [e] at h1
  have h2 := abs_lt.mp (lt_of_le_of_lt h1 hlt)
  have h3 := mem_box'.mp ha k
  have h4 : (j : ℝ) + 1 ≤ R := by exact_mod_cast h
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

lemma nb_mono (n : ℝ) {S T : Config} (h : S.1 ⊆ T.1) (a : Plane) : nb n S a ≤ nb n T a :=
  lintegral_mono' (Measure.restrict_mono h le_rfl) le_rfl

lemma nb_box_le (hn : 0 ≤ n) {L : ℕ} (ξ : Config) {x : Plane} (hx : x ∈ box L) :
    nb n ξ x ≤ ENNReal.ofReal (5 ^ n * (1 + 2 * L) ^ n) * Tf n ξ 0 := by
  have hr := mem_box.mp hx
  have hnorm : ‖intPt (idx x)‖ ≤ 2 * L := by
    refine norm_le_of_coord fun i => ?_
    rw [boxR, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hr
    have key : ∀ a : ℤ, -(L : ℤ) ≤ a ∧ a ≤ L → |(a : ℝ)| ≤ L := fun a ha =>
      abs_le.mpr ⟨by exact_mod_cast ha.1, by exact_mod_cast ha.2⟩
    fin_cases i
    · simpa [intPt] using key _ hr.1
    · simpa [intPt] using key _ hr.2
  calc nb n ξ x ≤ ENNReal.ofReal (5 ^ n) * Tf n ξ (idx x) := nb_le_Tf hn ξ (mem_cell_idx x)
    _ ≤ ENNReal.ofReal (5 ^ n) * (ENNReal.ofReal ((1 + 2 * L) ^ n) * Tf n ξ 0) := by
        refine mul_le_mul_right ((Tf_le_Tf_zero hn ξ _).trans (mul_le_mul_left ?_ _)) _
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) (by linarith) hn)
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

lemma wx_split (hn : 2 < n) (hm : n < m) {ξ : Config} {a : Plane} (h : nb n ξ a ≠ ⊤) (R : ℕ) :
    wx m n ξ a = wx m n (ib R ξ) a + wx m n (ξ.out (box R)) a := by
  have e : ξ.1 = (ib R ξ).1 ∪ (ξ.out (box R)).1 := by
    rw [ib_carrier]; exact (inter_union_diff _ _).symm
  have hd : Disjoint (ib R ξ).1 (ξ.out (box R)).1 := by
    rw [ib_carrier]; exact disjoint_left.mpr fun y h1 h2 => h2.2 h1.2
  have s1 : Summable ((fun y => Gen.V m n (dist a y)) ∘ ((↑) : (ib R ξ).1 → Plane)) :=
    (summable_iff hn hm _ a).mpr (ne_top_of_le_ne_top h (nb_mono n (by rw [e]; exact subset_union_left) a))
  have s2 : Summable ((fun y => Gen.V m n (dist a y)) ∘ ((↑) : (ξ.out (box R)).1 → Plane)) :=
    (summable_iff hn hm _ a).mpr (ne_top_of_le_ne_top h (nb_mono n diff_subset a))
  unfold wx
  rw [tsum_congr_set_coe (fun y => Gen.V m n (dist a y)) e]
  exact s1.tsum_union_disjoint hd s2

/-- The field of the points outside `box R`. -/
lemma wx_far (hn : 2 < n) (hm : n < m) : ∃ D : ℝ, 0 < D ∧ ∀ {j R : ℕ}, j + 1 ≤ R → ∀ (ξ : Config)
    {a : Plane}, a ∈ box j → nb n ξ a ≠ ⊤ →
      |wx m n (ξ.out (box R)) a| ≤ D * (nb n (ξ.out (box R)) a).toReal := by
  obtain ⟨D, hD, -, hV⟩ := V_bounds hn hm
  refine ⟨D, hD, fun {j R} hjR ξ {a} ha h => ?_⟩
  set ζ := ξ.out (box R) with hζ
  have hnt : nb n ζ a ≠ ⊤ := ne_top_of_le_ne_top h (nb_mono n diff_subset a)
  have hs := (summable_iff hn hm ζ a).mpr hnt
  have e : nb n ζ a = ∑' y : ζ.1, ENNReal.ofReal (kd n (a - y.1)) := by
    unfold nb; rw [Config.lintegral_meas]
  have hsk : Summable fun y : ζ.1 => kd n (a - y.1) := by
    rw [e] at hnt
    refine (ENNReal.summable_toReal hnt).congr fun y => ?_
    rw [ENNReal.toReal_ofReal (kd_pos n _).le]
  have e2 : (nb n ζ a).toReal = ∑' y : ζ.1, kd n (a - y.1) := by
    rw [e, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
    exact tsum_congr fun y => ENNReal.toReal_ofReal (kd_pos n _).le
  rw [e2, ← tsum_mul_left]
  unfold wx
  have h1 : |∑' y : ζ.1, Gen.V m n (dist a y.1)| ≤ ∑' y : ζ.1, |Gen.V m n (dist a y.1)| :=
    norm_tsum_le_tsum_norm hs.norm
  refine h1.trans (hs.abs.tsum_le_tsum (fun y => ?_) (hsk.mul_left D))
  have h2 := (hV _ (far_dist hjR ha y.2.2)).2
  rwa [dist_eq_norm] at h2 ⊢

/-- The change of the energy. -/
lemma ham_trunc (hn : 2 < n) (hm : n < m) (j : ℕ) : ∃ κ : ℝ, 0 < κ ∧ ∀ (μ : ℝ) {R : ℕ}, j + 1 ≤ R →
    ∀ {ξ : Config}, (∀ a, nb n ξ a ≠ ⊤) → ∀ {N : ℕ} {x : Fin N → Plane}, (∀ i, x i ∈ box j) →
      |ham m n μ ξ x - ham m n μ (ib R ξ) x| ≤ κ * (tl n R ξ).toReal * N := by
  have hn0 : (0 : ℝ) ≤ n := by linarith
  obtain ⟨D, hD, hfar⟩ := wx_far hn hm
  refine ⟨D * (5 ^ n * (1 + 2 * j) ^ n), by positivity, fun μ {R} hjR {ξ} hξ {N} {x} hx => ?_⟩
  have hTt : tl n R ξ ≠ ⊤ := ne_top_of_le_ne_top (Tf_ne_top_of_nb hn0 hξ 0) (tl_le n R ξ)
  have h1 : ∀ i, |wx m n (ξ.out (box R)) (x i)| ≤
      D * (5 ^ n * (1 + 2 * j) ^ n) * (tl n R ξ).toReal := by
    intro i
    refine (hfar hjR ξ (hx i) (hξ _)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hD.le
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTt)
      (nb_box_le hn0 (ξ.out (box R)) (hx i))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
  have e : ham m n μ ξ x - ham m n μ (ib R ξ) x = ∑ i, wx m n (ξ.out (box R)) (x i) := by
    unfold ham
    simp only [wx_split hn hm (hξ _) R, Finset.sum_add_distrib]
    ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### The error term -/

/-- `e^{β κ t N} - 1`, `t` the weighted number of points outside `box R`, `N` the number of points
in `Λ`. -/
noncomputable def Hf (n β κ : ℝ) (Λ : Set Plane) (R : ℕ) (S : Config) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (β * (κ * (tl n R S).toReal * (S.meas Λ).toReal)) - 1)

lemma measurable_Hf (n β κ : ℝ) {Λ : Set Plane} (hΛ : MeasurableSet Λ) (R : ℕ) :
    Measurable (Hf n β κ Λ R) := by
  have h1 : Measurable fun S : Config => S.meas Λ :=
    Config.measurable_meas_set measurable_id (measurable_snd hΛ)
  exact (((((measurable_tl n R).ennreal_toReal.const_mul κ).mul h1.ennreal_toReal).const_mul
    β).exp.sub_const 1).ennreal_ofReal

lemma Hf_jn (n β κ : ℝ) {Λ : Set Plane} (hΛ : MeasurableSet Λ) {R : ℕ} (hR : Λ ⊆ box R) {ξ : Config}
    (hd : Disjoint ξ.1 Λ) {N : ℕ} {y : Fin N → Plane} (hy : Function.Injective y) (hyΛ : ∀ i, y i ∈ Λ) :
    Hf n β κ Λ R (jn ξ (cf y)) =
      ENNReal.ofReal (Real.exp (β * (κ * (tl n R ξ).toReal * N)) - 1) := by
  have h1 : (jn ξ (cf y)).out (box R) = ξ.out (box R) := by
    apply Config.ext'
    change (range y ∪ ξ.1) \ box R = ξ.1 \ box R
    rw [union_diff_distrib, diff_eq_empty.mpr (range_subset_iff.mpr fun i => hR (hyΛ i)), empty_union]
  have h2 : (jn ξ (cf y)).meas Λ = N := by
    have e : ξ.out Λ = ξ := Config.ext' (sdiff_eq_left.mpr hd)
    have := Config.meas_add ξ hΛ hy hyΛ
    rwa [e] at this
  unfold Hf tl
  rw [h1, h2, ENNReal.toReal_natCast]

/-! ### Comparison of the conditional distributions -/

lemma ratio {I I' Z Z' E : ℝ≥0∞} (hI' : I' ≤ Z') (h0 : Z ≠ 0) (ht : Z ≠ ⊤) (h0' : Z' ≠ 0) (ht' : Z' ≠ ⊤)
    (h1 : I' ≤ I + E) (h2 : Z ≤ Z' + E) : Z'⁻¹ * I' ≤ Z⁻¹ * I + 2 * (Z⁻¹ * E) := by
  have hle : Z'⁻¹ * I' ≤ 1 := by
    rw [← ENNReal.inv_mul_cancel h0' ht']; exact mul_le_mul_right hI' _
  calc Z'⁻¹ * I' = Z⁻¹ * (Z * (Z'⁻¹ * I')) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul]
    _ ≤ Z⁻¹ * ((Z' + E) * (Z'⁻¹ * I')) := mul_le_mul_right (mul_le_mul_left h2 _) _
    _ = Z⁻¹ * (I' + E * (Z'⁻¹ * I')) := by
        rw [add_mul, ← mul_assoc Z', ENNReal.mul_inv_cancel h0' ht', one_mul]
    _ ≤ Z⁻¹ * (I + E + E * 1) := mul_le_mul_right (add_le_add h1 (mul_le_mul_right hle _)) _
    _ = _ := by ring

lemma ratio' {I I' Z Z' E : ℝ≥0∞} (hI' : I' ≤ Z') (h0 : Z ≠ 0) (ht : Z ≠ ⊤) (h0' : Z' ≠ 0) (ht' : Z' ≠ ⊤)
    (h1 : I ≤ I' + E) (h2 : Z' ≤ Z + E) : Z⁻¹ * I ≤ Z'⁻¹ * I' + 2 * (Z⁻¹ * E) := by
  have hle : Z'⁻¹ * I' ≤ 1 := by
    rw [← ENNReal.inv_mul_cancel h0' ht']; exact mul_le_mul_right hI' _
  calc Z⁻¹ * I ≤ Z⁻¹ * (I' + E) := mul_le_mul_right h1 _
    _ = Z⁻¹ * (Z' * (Z'⁻¹ * I') + E) := by
        rw [← mul_assoc Z', ENNReal.mul_inv_cancel h0' ht', one_mul]
    _ ≤ Z⁻¹ * ((Z + E) * (Z'⁻¹ * I') + E) :=
        mul_le_mul_right (add_le_add_left (mul_le_mul_left h2 _) _) _
    _ = Z⁻¹ * Z * (Z'⁻¹ * I') + Z⁻¹ * (E * (Z'⁻¹ * I') + E) := by ring
    _ ≤ 1 * (Z'⁻¹ * I') + Z⁻¹ * (E * 1 + E) := by
        rw [ENNReal.inv_mul_cancel h0 ht]
        exact add_le_add_right (mul_le_mul_right (add_le_add_left (mul_le_mul_right hle _) _) _) _
    _ = _ := by ring

/-- Replacing the exterior configuration by its part in `box R`. -/
theorem gk_trunc (hn : 2 < n) (hm : n < m) (hβ : 0 ≤ β) (μ : ℝ) (j : ℕ) : ∃ κ : ℝ, 0 < κ ∧
    ∀ {Λ : Set Plane}, MeasurableSet Λ → Λ ⊆ box j → ∀ {R : ℕ}, j + 1 ≤ R → ∀ {ξ : Config},
      (∀ a, nb n ξ a ≠ ⊤) → Disjoint ξ.1 Λ → ∀ {f : Config → ℝ≥0∞}, Measurable f → (∀ S, f S ≤ 1) →
      (∀ (N : ℕ) (y : Fin N → Plane), (∀ i, y i ∈ Λ) → f (jn (ib R ξ) (cf y)) = f (jn ξ (cf y))) →
      ∫⁻ S, f S ∂gk m n β μ Λ (ib R ξ) ≤
          ∫⁻ S, f S ∂gk m n β μ Λ ξ + 2 * ∫⁻ S, Hf n β κ Λ R S ∂gk m n β μ Λ ξ ∧
        ∫⁻ S, f S ∂gk m n β μ Λ ξ ≤
          ∫⁻ S, f S ∂gk m n β μ Λ (ib R ξ) + 2 * ∫⁻ S, Hf n β κ Λ R S ∂gk m n β μ Λ ξ := by
  obtain ⟨κ, hκ, hham⟩ := ham_trunc hn hm j
  refine ⟨κ, hκ, fun {Λ} hΛ hΛj {R} hjR {ξ} hξ hd {f} hf hf1 hloc => ?_⟩
  set ξ' := ib R ξ with hξ'
  have hξ'nb : ∀ a, nb n ξ' a ≠ ⊤ := fun a => ne_top_of_le_ne_top (hξ a)
    (nb_mono n (by rw [hξ', ib_carrier]; exact inter_subset_left) a)
  have hΛR : Λ ⊆ box R := hΛj.trans (box_mono (by omega))
  have hH := measurable_Hf n β κ hΛ R
  have hw := measurable_gw' m n β μ ξ
  have hw' := measurable_gw' m n β μ ξ'
  have hj := measurable_jn' ξ
  have hj' := measurable_jn' ξ'
  set t := (tl n R ξ).toReal with ht
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  -- the pointwise inequalities
  have key : ∀ (N : ℕ) (y : Fin N → Plane), Function.Injective y → (∀ i, y i ∈ Λ) →
      gw m n β μ ξ' (cf y) ≤ gw m n β μ ξ (cf y) + gw m n β μ ξ (cf y) * Hf n β κ Λ R (jn ξ (cf y)) ∧
      gw m n β μ ξ (cf y) ≤ gw m n β μ ξ' (cf y) + gw m n β μ ξ (cf y) * Hf n β κ Λ R (jn ξ (cf y)) := by
    intro N y hy hyΛ
    rw [Hf_jn n β κ hΛ hΛR hd hy hyΛ, gw_cf hn hm β μ ξ hy, gw_cf hn hm β μ ξ' hy,
      gWeight_eq hn hm hξ, gWeight_eq hn hm hξ'nb]
    have h1 := abs_le.mp (hham μ hjR hξ fun i => hΛj (hyΛ i))
    rw [← ht] at h1
    set u : ℝ := β * (κ * t * N) with hu
    have hu0 : 0 ≤ u := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1.1 hβ
    have h3 := mul_le_mul_of_nonneg_left h1.2 hβ
    have hexp := Real.add_one_le_exp u
    have hexp' := Real.add_one_le_exp (-u)
    have hp := Real.exp_pos (-β * ham m n μ ξ y)
    have hp' := Real.exp_pos (-β * ham m n μ ξ' y)
    rw [← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_add hp.le (mul_nonneg hp.le (by linarith)),
      ← ENNReal.ofReal_add hp'.le (mul_nonneg hp.le (by linarith))]
    constructor
    · refine ENNReal.ofReal_le_ofReal ?_
      have h4 : Real.exp (-β * ham m n μ ξ' y) ≤ Real.exp (-β * ham m n μ ξ y + u) :=
        Real.exp_le_exp.mpr (by rw [hu]; linarith)
      rw [Real.exp_add] at h4
      linarith
    · refine ENNReal.ofReal_le_ofReal ?_
      have h4 : Real.exp (-β * ham m n μ ξ y + -u) ≤ Real.exp (-β * ham m n μ ξ' y) :=
        Real.exp_le_exp.mpr (by rw [hu]; linarith)
      rw [Real.exp_add] at h4
      nlinarith
  -- the integrals
  set E := ∫⁻ T, gw m n β μ ξ T * Hf n β κ Λ R (jn ξ T) ∂mQ Λ with hE
  have hEm : Measurable fun T => gw m n β μ ξ T * Hf n β κ Λ R (jn ξ T) := hw.mul (hH.comp hj)
  have hIm : Measurable fun T => gw m n β μ ξ T * f (jn ξ T) := hw.mul (hf.comp hj)
  have hIm' : Measurable fun T => gw m n β μ ξ' T * f (jn ξ' T) := hw'.mul (hf.comp hj')
  have a1 : ∫⁻ T, gw m n β μ ξ' T * f (jn ξ' T) ∂mQ Λ ≤ ∫⁻ T, gw m n β μ ξ T * f (jn ξ T) ∂mQ Λ + E := by
    rw [hE, ← lintegral_add_right _ hEm]
    refine lintegral_mQ_mono hΛ hIm' (hIm.add hEm) fun N y hy hyΛ => ?_
    rw [hloc N y hyΛ]
    refine (mul_le_mul_left (key N y hy hyΛ).1 _).trans ?_
    rw [add_mul]
    exact add_le_add_right (mul_le_of_le_one_right zero_le (hf1 _)) _
  have a2 : ∫⁻ T, gw m n β μ ξ T * f (jn ξ T) ∂mQ Λ ≤ ∫⁻ T, gw m n β μ ξ' T * f (jn ξ' T) ∂mQ Λ + E := by
    rw [hE, ← lintegral_add_right _ hEm]
    refine lintegral_mQ_mono hΛ hIm (hIm'.add hEm) fun N y hy hyΛ => ?_
    rw [hloc N y hyΛ]
    refine (mul_le_mul_left (key N y hy hyΛ).2 _).trans ?_
    rw [add_mul]
    exact add_le_add_right (mul_le_of_le_one_right zero_le (hf1 _)) _
  have a3 : zq m n β μ Λ ξ' ≤ zq m n β μ Λ ξ + E := by
    unfold zq
    rw [hE, ← lintegral_add_right _ hEm]
    exact lintegral_mQ_mono hΛ hw' (hw.add hEm) fun N y hy hyΛ => (key N y hy hyΛ).1
  have a4 : zq m n β μ Λ ξ ≤ zq m n β μ Λ ξ' + E := by
    unfold zq
    rw [hE, ← lintegral_add_right _ hEm]
    exact lintegral_mQ_mono hΛ hw (hw'.add hEm) fun N y hy hyΛ => (key N y hy hyΛ).2
  have a5 : ∫⁻ T, gw m n β μ ξ' T * f (jn ξ' T) ∂mQ Λ ≤ zq m n β μ Λ ξ' :=
    lintegral_mono fun T => mul_le_of_le_one_right zero_le (hf1 _)
  have z0 := zq_ne_zero hn hm β μ hΛ ξ
  have z1 := zq_ne_top hn hm hβ μ hΛj hξ
  have z0' := zq_ne_zero hn hm β μ hΛ ξ'
  have z1' := zq_ne_top hn hm hβ μ hΛj hξ'nb
  rw [lintegral_gk _ _ _ _ _ _ hf, lintegral_gk _ _ _ _ _ _ hf, lintegral_gk _ _ _ _ _ _ hH]
  exact ⟨ratio a5 z0 z1 z0' z1' a1 a4, ratio' a5 z0 z1 z0' z1' a2 a3⟩

/-! ### The error term is small -/

lemma exp_sub_one_le {θ v : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : Real.exp (θ * v) - 1 ≤ θ * Real.exp v := by
  have h := convexOn_exp.2 (mem_univ v) (mem_univ 0) h0 (sub_nonneg.mpr h1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  linarith

/-- The number of points in `box j`. -/
lemma meas_box_le (hn : 0 ≤ n) (j : ℕ) (S : Config) :
    S.meas (box j) ≤ ENNReal.ofReal ((1 + 2 * j) ^ n) * Tf n S 0 := by
  have h1 : box j ⊆ ⋃ r ∈ boxR j, cell r := fun x hx =>
    mem_iUnion₂.mpr ⟨idx x, mem_box.mp hx, mem_cell_idx x⟩
  calc S.meas (box j) ≤ ∑ r ∈ boxR j, cnt S r :=
        (measure_mono h1).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ r ∈ boxR j, ENNReal.ofReal ((1 + 2 * j) ^ n) * (kw n (0 - r) * cnt S r) := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [← mul_assoc]
        refine le_mul_of_one_le_left zero_le ?_
        unfold kw kd
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have hnorm : ‖intPt (0 - r)‖ ≤ 2 * j := by
          refine norm_le_of_coord fun i => ?_
          rw [boxR, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hr
          have key : ∀ a : ℤ, -(j : ℤ) ≤ a ∧ a ≤ j → |(a : ℝ)| ≤ j := fun a ha =>
            abs_le.mpr ⟨by exact_mod_cast ha.1, by exact_mod_cast ha.2⟩
          fin_cases i
          · simpa [intPt] using key _ hr.1
          · simpa [intPt] using key _ hr.2
        have h2 : (1 + 2 * (j : ℝ)) ^ (-n) ≤ (1 + ‖intPt (0 - r)‖) ^ (-n) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        have h3 : (1 + 2 * (j : ℝ)) ^ n * (1 + 2 * (j : ℝ)) ^ (-n) = 1 := by
          rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
        exact h3.symm.le.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_right (ENNReal.sum_le_tsum _) _

/-- The mean of the error term tends to zero, uniformly in the law. -/
theorem Hf_mean (hn : 2 < n) (hm : n < m) (hβ : 0 < β) (μ : ℝ) {κ : ℝ} (hκ : 0 < κ) (j : ℕ) :
    ∃ δ : ℕ → ℝ≥0∞, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ R in atTop, ∀ P : Measure Config, IsLocal m n β μ P →
      ∀ {Λ : Set Plane}, Λ ⊆ box j → ∫⁻ S, Hf n β κ Λ R S ∂P ≤ δ R := by
  classical
  have hn0 : (0 : ℝ) ≤ n := by linarith
  set c : ℝ := (1 + 2 * j) ^ n with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨C₁, hC₁, h1⟩ := exp_sqL hn hm hβ μ (κ := β * κ) (by positivity)
  obtain ⟨C₂, hC₂, h2⟩ := exp_sqL hn hm hβ μ (κ := β * κ * c ^ 2) (by positivity)
  set k : ℕ → ℝ≥0∞ := fun R => ∑' r, if r ∈ boxR R then 0 else kw n (0 - r) with hk
  have hk0 : Tendsto k atTop (𝓝 0) := tendsto_tail (by rw [tsum_kw]; exact kap_ne_top hn)
  refine ⟨fun R => k R * (ENNReal.ofReal C₁ + ENNReal.ofReal C₂), ?_, ?_⟩
  · have := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal C₁ + ENNReal.ofReal C₂) hk0
      (Or.inr (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩))
    rwa [zero_mul] at this
  filter_upwards [hk0.eventually (gt_mem_nhds one_pos)] with R hR1 P hP Λ hΛj
  have hkt : k R ≠ ⊤ := ne_top_of_lt hR1
  have hkp : k R ≠ 0 := by
    have h3 : ((R : ℤ) + 1, (0 : ℤ)) ∉ boxR R := by
      rw [boxR, Finset.mem_product, Finset.mem_Icc]; simp
    have h4 := ENNReal.le_tsum (f := fun r => if r ∈ boxR R then 0 else kw n (0 - r)) ((R : ℤ) + 1, 0)
    simp only [if_neg h3] at h4
    exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (kd_pos n _)) h4).ne'
  set w : ℤ × ℤ → ℝ≥0∞ := fun r => (k R)⁻¹ * if r ∈ boxR R then 0 else kw n (0 - r) with hw
  have hw1 : ∑' r, w r = 1 := by
    rw [hw, ENNReal.tsum_mul_left]; exact ENNReal.inv_mul_cancel hkp hkt
  have hpt : ∀ᵐ S ∂P, Hf n β κ Λ R S ≤ k R *
      (∑' r, w r * ENNReal.ofReal (Real.exp (β * κ * (Tf n S r).toReal ^ (2 : ℝ))) +
        ENNReal.ofReal (Real.exp (β * κ * c ^ 2 * (Tf n S 0).toReal ^ 2))) := by
    filter_upwards [hP.tf 0, ae_all_iff.mpr hP.tf] with S hS hSr
    set X := ∑' r, w r * cnt S r with hX
    have e1 : tl n R S = k R * X := by
      rw [tl_eq, hX, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun r => ?_
      rw [hw]
      simp only
      rw [← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hkp hkt, one_mul]
      split_ifs
      · rw [zero_mul]
      · rfl
    have hXt : X ≠ ⊤ := by
      intro h
      have := ne_top_of_le_ne_top hS (tl_le n R S)
      rw [e1, h, ENNReal.mul_top hkp] at this
      exact this rfl
    set x := X.toReal with hx
    have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
    set N := (S.meas Λ).toReal with hN
    have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
    set θ := (k R).toReal with hθ
    have hθ0 : 0 ≤ θ := ENNReal.toReal_nonneg
    have hθ1 : θ ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hR1.le
      simpa using this
    have hNc : N ≤ c * (Tf n S 0).toReal := by
      have h3 := (measure_mono hΛj).trans (meas_box_le hn0 j S)
      have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS) h3
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0.le] at h4
    have hJ := jensen_expPow hw1 (fun r => cnt_ne_top S r) hXt (a := β * κ) (p := 2) (by positivity)
      (by norm_num)
    have hJ2 : ∑' r, w r * ENNReal.ofReal (Real.exp (β * κ * (cnt S r).toReal ^ (2 : ℝ))) ≤
        ∑' r, w r * ENNReal.ofReal (Real.exp (β * κ * (Tf n S r).toReal ^ (2 : ℝ))) := by
      refine ENNReal.tsum_le_tsum fun r => mul_le_mul_right ?_ _
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      exact Real.rpow_le_rpow ENNReal.toReal_nonneg
        (ENNReal.toReal_mono (hSr r) (cnt_le_Tf n S r)) (by norm_num)
    have h5 : Real.exp (β * κ * (x * N)) ≤ Real.exp (β * κ * x ^ (2 : ℝ)) +
        Real.exp (β * κ * c ^ 2 * (Tf n S 0).toReal ^ 2) := by
      have p1 := Real.exp_pos (β * κ * x ^ (2 : ℝ))
      have p2 := Real.exp_pos (β * κ * c ^ 2 * (Tf n S 0).toReal ^ 2)
      rcases le_total N x with h | h
      · have h6 : Real.exp (β * κ * (x * N)) ≤ Real.exp (β * κ * x ^ (2 : ℝ)) := by
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
          rw [Real.rpow_two]; nlinarith
        linarith
      · have h6 : Real.exp (β * κ * (x * N)) ≤ Real.exp (β * κ * c ^ 2 * (Tf n S 0).toReal ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          rw [mul_assoc (β * κ)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := pow_le_pow_left₀ hN0 hNc 2
          nlinarith
        linarith
    have h7 : Real.exp (β * (κ * (tl n R S).toReal * N)) - 1 ≤ θ * (Real.exp (β * κ * x ^ (2 : ℝ)) +
        Real.exp (β * κ * c ^ 2 * (Tf n S 0).toReal ^ 2)) := by
      have e2 : β * (κ * (tl n R S).toReal * N) = θ * (β * κ * (x * N)) := by
        rw [e1, ENNReal.toReal_mul]; ring
      rw [e2]
      exact (exp_sub_one_le hθ0 hθ1).trans (mul_le_mul_of_nonneg_left h5 hθ0)
    unfold Hf
    refine (ENNReal.ofReal_le_ofReal h7).trans ?_
    rw [ENNReal.ofReal_mul hθ0, ENNReal.ofReal_toReal hkt,
      ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    exact mul_le_mul_right (add_le_add_left (hJ.trans hJ2) _) _
  refine (lintegral_mono_ae hpt).trans ?_
  have hm2 : Measurable fun S : Config =>
      ENNReal.ofReal (Real.exp (β * κ * c ^ 2 * (Tf n S 0).toReal ^ 2)) :=
    (((measurable_Tf n 0).ennreal_toReal.pow_const 2).const_mul _).exp.ennreal_ofReal
  have hm1 : ∀ r, Measurable fun S : Config =>
      ENNReal.ofReal (Real.exp (β * κ * (Tf n S r).toReal ^ (2 : ℝ))) := fun r =>
    measurable_expPow (β * κ) 2 (measurable_Tf n r)
  rw [lintegral_const_mul' _ _ hkt, lintegral_add_right _ hm2,
    lintegral_tsum fun r => ((hm1 r).const_mul _).aemeasurable]
  refine mul_le_mul_right (add_le_add ?_ (h2 P hP 0)) _
  calc ∑' r, ∫⁻ S, w r * ENNReal.ofReal (Real.exp (β * κ * (Tf n S r).toReal ^ (2 : ℝ))) ∂P
      ≤ ∑' r, w r * ENNReal.ofReal C₁ := by
        refine ENNReal.tsum_le_tsum fun r => ?_
        rw [lintegral_const_mul _ (hm1 r)]
        refine mul_le_mul_right ?_ _
        simp only [Real.rpow_two]
        exact h1 P hP r
    _ = _ := by rw [ENNReal.tsum_mul_right, hw1, one_mul]

/-- For a fixed exterior configuration the error term tends to zero. -/
theorem Hf_tendsto (hn : 2 < n) (hm : n < m) (hβ : 0 ≤ β) (μ κ : ℝ) {j : ℕ}
    {Λ : Set Plane} (hΛ : MeasurableSet Λ) (hΛj : Λ ⊆ box j) {ξ : Config} (hξ : ∀ a, nb n ξ a ≠ ⊤)
    (hd : Disjoint ξ.1 Λ) :
    Tendsto (fun R => ∫⁻ S, Hf n β κ Λ R S ∂gk m n β μ Λ ξ) atTop (𝓝 0) := by
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hT := Tf_ne_top_of_nb hn0 hξ 0
  have h0 := tendsto_tl hT
  have hz := zq_ne_top hn hm hβ (μ + κ) hΛj hξ
  have hlim : Tendsto (fun R => tl n R ξ * ((zq m n β μ Λ ξ)⁻¹ * zq m n β (μ + κ) Λ ξ)) atTop (𝓝 0) := by
    have h1 : (zq m n β μ Λ ξ)⁻¹ * zq m n β (μ + κ) Λ ξ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (zq_ne_zero hn hm β μ hΛ ξ)) hz
    have := ENNReal.Tendsto.mul_const (b := (zq m n β μ Λ ξ)⁻¹ * zq m n β (μ + κ) Λ ξ) h0 (Or.inr h1)
    rwa [zero_mul] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h0.eventually (gt_mem_nhds one_pos), eventually_ge_atTop j] with R hR1 hjR
  have hH := measurable_Hf n β κ hΛ R
  have hw := measurable_gw' m n β μ ξ
  have hw2 := measurable_gw' m n β (μ + κ) ξ
  rw [lintegral_gk _ _ _ _ _ _ hH]
  have h1 : ∫⁻ T, gw m n β μ ξ T * Hf n β κ Λ R (jn ξ T) ∂mQ Λ ≤ tl n R ξ * zq m n β (μ + κ) Λ ξ := by
    unfold zq
    rw [← lintegral_const_mul _ hw2]
    refine lintegral_mQ_mono hΛ (hw.mul (hH.comp (measurable_jn' ξ))) (hw2.const_mul _)
      fun N y hy hyΛ => ?_
    have hRt : tl n R ξ ≠ ⊤ := ne_top_of_lt hR1
    set t := (tl n R ξ).toReal with ht
    have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
    have ht1 : t ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hR1.le
      simpa using this
    rw [Hf_jn n β κ hΛ (hΛj.trans (box_mono hjR)) hd hy hyΛ, gw_cf hn hm β μ ξ hy,
      gw_cf hn hm β (μ + κ) ξ hy, gWeight_eq hn hm hξ, gWeight_eq hn hm hξ, ← ht,
      ← ENNReal.ofReal_toReal hRt, ← ht, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul ht0]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : β * (κ * t * N) = t * (β * κ * N) := by ring
    have h2 := exp_sub_one_le (v := β * κ * N) ht0 ht1
    rw [e]
    have e2 : -β * ham m n (μ + κ) ξ y = -β * ham m n μ ξ y + β * κ * N := by unfold ham; ring
    rw [e2, Real.exp_add]
    have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-β * ham m n μ ξ y)).le
    linarith
  refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
  ring

end LJ.Exp
