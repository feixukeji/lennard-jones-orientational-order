import LJLow.Rim
import LJLocal.CanonHard

/-!
# Convex containers

The frontier of a convex set is covered by at most `6 (w₀ + w₁ + 1)` unit discs, where `w₀, w₁` are its widths.  The number of
lattice points near a convex set is compared with its area.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace LJ.Low

open LJ LowStatement Local

/-! ### Covering the frontier -/

lemma support_normal {D : Set Plane} (hconv : Convex ℝ D) (hint : (interior D).Nonempty) {z : Plane} (hz : z ∈ frontier D) :
    ∃ ν : Plane, ‖ν‖ = 1 ∧ ∀ y ∈ D, inner ℝ ν (y - z) ≤ 0 := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hz.2
  have h1 : ∀ y ∈ D, f y ≤ f z := fun y hy => by
    have h2 : y ∈ closure (interior D) := by
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]; exact subset_closure hy
    exact closure_minimal (fun a ha => (hf a ha).le) (isClosed_le f.continuous continuous_const) h2
  set v := (InnerProductSpace.toDual ℝ Plane).symm f with hv
  have hvf : ∀ y, inner ℝ v y = f y := fun y => by rw [hv, InnerProductSpace.toDual_symm_apply]
  have hv0 : v ≠ 0 := fun h => by
    obtain ⟨a, ha⟩ := hint
    have h2 := hf a ha
    rw [← hvf, ← hvf, h, inner_zero_left, inner_zero_left] at h2
    exact lt_irrefl _ h2
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne'], fun y hy => ?_⟩
  rw [real_inner_smul_left, inner_sub_right, hvf, hvf]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [h1 y hy])

/-- Separated points of the frontier. -/
lemma sep_card {D : Set Plane} (hc : IsCompact D) (hconv : Convex ℝ D) (hint : (interior D).Nonempty) {c w : Fin 2 → ℝ}
    (hw : Widths D c w) (hw0 : ∀ i, 0 ≤ w i) (J : Finset Plane) (hJ : ∀ z ∈ J, z ∈ frontier D)
    (hs : ∀ z ∈ J, ∀ z' ∈ J, z ≠ z' → 1 < ‖z - z'‖) : (J.card : ℝ) ≤ 6 * (w 0 + w 1 + 1) := by
  classical
  have hz : ∀ z : J, ∃ ν : Plane, ‖ν‖ = 1 ∧ ∀ y ∈ D, inner ℝ ν (y - z.1) ≤ 0 := fun z => support_normal hconv hint (hJ z.1 z.2)
  choose ν hν1 hν using hz
  set D1 := thick 0 (1 / 2) D with hD1
  set D2 := thick 1 (1 / 2) D1 with hD2
  have c1 : IsCompact D1 := thick_compact hc 0 _
  have c2 : IsCompact D2 := thick_compact c1 1 _
  have v1 : Convex ℝ D1 := thick_convex hconv 0 _
  have w1 : Widths D1 (fun i => if i = 0 then c 0 - 1 / 2 else c 1) (fun i => if i = 0 then w 0 + 1 else w 1) := by
    rintro z ⟨u, hu, huz⟩ i
    have h1 := hw _ huz
    have h2 := abs_le.mp hu
    have h30 := h1 0
    have h31 := h1 1
    simp only [PiLp.add_apply, PiLp.smul_apply, dir, pt, smul_eq_mul, ite_true] at h30 h31
    norm_num at h30 h31
    fin_cases i
    · simp only [Fin.zero_eta, ite_true]
      constructor <;> linarith
    · simp only [Fin.mk_one, one_ne_zero, ite_false]
      exact h31
  have hvol : volume D2 ≤ volume D + ENNReal.ofReal (w 0 + w 1 + 1) := by
    have h1 := vol_thick hc hconv hw 0 (h := 1 / 2) (by norm_num)
    have h2 := vol_thick c1 v1 w1 1 (h := 1 / 2) (by norm_num)
    norm_num at h1 h2
    refine h2.trans ((add_le_add h1 le_rfl).trans ?_)
    rw [add_assoc, ← ENNReal.ofReal_add (hw0 1) (by linarith [hw0 0])]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
  -- the small discs
  have hball : ∀ z : J, Metric.ball (z.1 + (1 / 4 : ℝ) • ν z) (1 / 4) ⊆ D2 \ D := fun z x hx => by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    constructor
    · set u := z.1 - x with hu
      have hun : ‖u‖ ≤ 1 / 2 := by
        have h1 : u = -(x - (z.1 + (1 / 4 : ℝ) • ν z)) - (1 / 4 : ℝ) • ν z := by rw [hu]; abel
        rw [h1]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg, norm_smul, hν1, Real.norm_of_nonneg (by norm_num)]
        linarith
      have hz' : z.1 ∈ D := by
        have := frontier_subset_closure (hJ z.1 z.2)
        rwa [hc.isClosed.closure_eq] at this
      have hu0 := (PiLp.norm_apply_le u 0).trans hun
      have hu1 := (PiLp.norm_apply_le u 1).trans hun
      rw [Real.norm_eq_abs] at hu0 hu1
      refine ⟨u 1, hu1, u 0, hu0, ?_⟩
      have h2 := eq_combo u
      have h3 : x + u 1 • dir 1 + u 0 • dir 0 = z.1 := by
        rw [add_assoc, add_comm (u 1 • dir 1), ← h2, hu]; abel
      rw [h3]; exact hz'
    · intro hxD
      have h1 := hν z x hxD
      have h2 : x - z.1 = (x - (z.1 + (1 / 4 : ℝ) • ν z)) + (1 / 4 : ℝ) • ν z := by abel
      rw [h2, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν1] at h1
      have h3 := (abs_le.mp (abs_real_inner_le_norm (ν z) (x - (z.1 + (1 / 4 : ℝ) • ν z)))).1
      rw [hν1, one_mul] at h3
      linarith
  have hdisj : Pairwise fun z z' : J => Disjoint (Metric.ball (z.1 + (1 / 4 : ℝ) • ν z) (1 / 4))
      (Metric.ball (z'.1 + (1 / 4 : ℝ) • ν z') (1 / 4)) := fun z z' hne => by
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    rw [Metric.mem_ball, dist_eq_norm] at hx hx'
    have h1 := hs z.1 z.2 z'.1 z'.2 fun h => hne (Subtype.ext h)
    have h2 : z.1 - z'.1 = -(x - (z.1 + (1 / 4 : ℝ) • ν z)) - (1 / 4 : ℝ) • ν z + ((x - (z'.1 + (1 / 4 : ℝ) • ν z')) +
        (1 / 4 : ℝ) • ν z') := by abel
    rw [h2] at h1
    have h3 : ∀ z : J, ‖(1 / 4 : ℝ) • ν z‖ = 1 / 4 := fun z => by rw [norm_smul, hν1, Real.norm_of_nonneg (by norm_num), mul_one]
    have h4 := (norm_add_le (-(x - (z.1 + (1 / 4 : ℝ) • ν z)) - (1 / 4 : ℝ) • ν z) ((x - (z'.1 + (1 / 4 : ℝ) • ν z')) +
        (1 / 4 : ℝ) • ν z')).trans (add_le_add (norm_sub_le _ _) (norm_add_le _ _))
    rw [norm_neg, h3, h3] at h4
    linarith
  have hsum : ∑ z : J, volume (Metric.ball (z.1 + (1 / 4 : ℝ) • ν z) (1 / 4)) ≤ ENNReal.ofReal (w 0 + w 1 + 1) := by
    rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion hdisj fun _ => Metric.isOpen_ball.measurableSet]
    refine (measure_mono (iUnion_subset hball)).trans ?_
    have hDD : D ⊆ D2 := fun x hx => ⟨0, by norm_num, 0, by norm_num, by simpa using hx⟩
    rw [measure_sdiff hDD hc.isClosed.measurableSet.nullMeasurableSet hc.measure_lt_top.ne]
    exact tsub_le_iff_left.mpr hvol
  have hb : ∀ x : Plane, volume (Metric.ball x (1 / 4 : ℝ)) = ENNReal.ofReal (π / 16) := fun x => by
    rw [InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp [Plane])]
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; simp [Plane]; ring
  simp_rw [hb] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hsum
  have h1 := (ENNReal.ofReal_le_ofReal_iff (by linarith [hw0 0, hw0 1])).mp hsum
  have h2 := Real.pi_gt_three
  have h3 : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
  nlinarith

/-- **The frontier of a convex set.** -/
theorem convex_rim {D : Set Plane} (hc : IsCompact D) (hconv : Convex ℝ D) (hint : (interior D).Nonempty) {c w : Fin 2 → ℝ}
    (hw : Widths D c w) (hw0 : ∀ i, 0 ≤ w i) : ∃ J : Finset Plane, (J.card : ℝ) ≤ 6 * (w 0 + w 1 + 1) ∧ Rim D J := by
  classical
  let P : ℕ → Prop := fun k => ∃ J : Finset Plane, J.card = k ∧ (∀ z ∈ J, z ∈ frontier D) ∧
    ∀ z ∈ J, ∀ z' ∈ J, z ≠ z' → 1 < ‖z - z'‖
  have hP0 : P 0 := ⟨∅, rfl, by simp, by simp⟩
  have hB : ∀ k, P k → k ≤ ⌊6 * (w 0 + w 1 + 1)⌋₊ := by
    rintro k ⟨J, rfl, h1, h2⟩
    exact Nat.le_floor (sep_card hc hconv hint hw hw0 J h1 h2)
  obtain ⟨J, hJ, h1, h2⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le ⌊6 * (w 0 + w 1 + 1)⌋₊) hP0
  refine ⟨J, sep_card hc hconv hint hw hw0 J h1 h2, fun z hz => ?_⟩
  by_contra hcon
  push Not at hcon
  have hzJ : z ∉ J := fun h => by have := hcon z h; rw [sub_self, norm_zero] at this; linarith
  have h3 : P (J.card + 1) := by
    refine ⟨insert z J, Finset.card_insert_of_notMem hzJ, fun y hy => ?_, fun y hy y' hy' hne => ?_⟩
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hz
      · exact h1 y hy
    · rcases Finset.mem_insert.mp hy with h3 | h3 <;> rcases Finset.mem_insert.mp hy' with h4 | h4
      · exact absurd (h3.trans h4.symm) hne
      · rw [h3]; exact hcon y' h4
      · rw [h4, norm_sub_rev]; exact hcon y h3
      · exact h2 y h3 y' h4 hne
  have h4 := Nat.le_findGreatest (P := P) (hB _ h3) h3
  omega

/-- The frontier of the container. -/
theorem hard_rim {ρ k : ℝ} (hρ : 0 < ρ) (hk : 0 ≤ k) {N : ℕ} (hN : 1 ≤ N) {Λ : Set Plane} (h : HardBox ρ k N Λ) :
    ∃ J : Finset Plane, (J.card : ℝ) ≤ 6 * (k + 1) * √N ∧ Rim Λ J := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs : 1 ≤ √N := Real.one_le_sqrt.mpr hN1
  have hv : volume Λ ≠ 0 := by rw [h.area]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨c, hw⟩ := hard_widths h.compact h.convex hv (by positivity) h.perimeter
  obtain ⟨J, hJ, hR⟩ := convex_rim h.compact h.convex (interior_nonempty_of_volume h.compact h.convex hv) hw
    fun _ => by positivity
  refine ⟨J, hJ.trans ?_, hR⟩
  linarith

/-! ### Counting sites -/

lemma volume_fdom_eq {ℓ : ℝ} (hℓ : 0 < ℓ) : volume (fdom ℓ) = ENNReal.ofReal (√3 / 2 * ℓ ^ 2) := by
  rw [vol_slices 0 (measurableSet_fdom ℓ)]
  have h1 : ∀ y, volume {x | pt 0 x y ∈ fdom ℓ} = (Ico 0 (√3 / 2 * ℓ)).indicator (fun _ => ENNReal.ofReal ℓ) y := by
    intro y
    have e : ∀ x, pt 0 x y 0 = x ∧ pt 0 x y 1 = y := fun x => by simp [pt]
    by_cases hy : y ∈ Ico 0 (√3 / 2 * ℓ)
    · rw [indicator_of_mem hy]
      have h2 : {x | pt 0 x y ∈ fdom ℓ} = Ico (y / √3) (y / √3 + ℓ) := by
        ext x
        simp only [fdom, Set.mem_ofPred_eq, (e x).1, (e x).2, mem_Ico]
        constructor
        · rintro ⟨-, h3, h4⟩; constructor <;> linarith
        · rintro ⟨h3, h4⟩; exact ⟨hy, by linarith, by linarith⟩
      rw [h2, Real.volume_Ico, add_sub_cancel_left]
    · rw [indicator_of_notMem hy]
      refine measure_mono_null (fun x hx => hy ?_) measure_empty
      have h1 := hx.1
      rwa [(e x).2] at h1
  simp_rw [h1]
  rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul hℓ.le]
  congr 1; ring

/-- The union of the translates of `fdom` by the sites of `S`. -/
def fUn (ℓ : ℝ) (S : Finset Site) : Set Plane := ⋃ p ∈ S, {z | z - triPoint ℓ p ∈ fdom ℓ}

lemma fdom_norm {ℓ : ℝ} (hℓ : 0 < ℓ) {z : Plane} (hz : z ∈ fdom ℓ) : ‖z‖ ≤ 2 * ℓ := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  have hs : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √3 := by positivity
  have h5 : z 1 / √3 ≤ ℓ / 2 := by rw [div_le_iff₀ hs0]; nlinarith
  have h6 : 0 ≤ z 1 / √3 := by positivity
  have h7 : √3 ≤ 2 := by nlinarith
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h8 : z 1 ≤ ℓ := by nlinarith
  have h9 : 0 ≤ z 0 := by linarith
  have h10 : z 0 ≤ 3 / 2 * ℓ := by linarith
  nlinarith

lemma volume_fUn {ℓ : ℝ} (hℓ : 0 < ℓ) (S : Finset Site) : volume (fUn ℓ S) = ENNReal.ofReal (S.card * (√3 / 2 * ℓ ^ 2)) := by
  have hm : ∀ p : Site, MeasurableSet {z : Plane | z - triPoint ℓ p ∈ fdom ℓ} := fun p =>
    (measurable_id.sub_const _) (measurableSet_fdom ℓ)
  unfold fUn
  rw [measure_biUnion_finset (fun p _ q _ hpq => ?_) fun p _ => hm p]
  · have h1 : ∀ p : Site, volume {z : Plane | z - triPoint ℓ p ∈ fdom ℓ} = ENNReal.ofReal (√3 / 2 * ℓ ^ 2) := fun p => by
      rw [← volume_fdom_eq hℓ]
      have : {z : Plane | z - triPoint ℓ p ∈ fdom ℓ} = (fun z => z + -triPoint ℓ p) ⁻¹' fdom ℓ := by
        ext z; simp [sub_eq_add_neg]
      rw [this, measure_preimage_add_right]
    simp_rw [h1]
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  · refine Set.disjoint_left.mpr fun z hz hz' => hpq ?_
    exact ((mem_fdom_iff hℓ z p).mp hz).trans ((mem_fdom_iff hℓ z q).mp hz').symm

/-- The sites near a set with a short boundary: their number and their boundary. -/
theorem sites_near {ℓ : ℝ} (hℓ : 0 < ℓ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (D : Set Plane) (J : Finset Plane), Rim D J → IsCompact D →
    ∀ S : Finset Site, (∀ p, p ∈ S ↔ ∃ z ∈ D, ‖triPoint ℓ p - z‖ ≤ 1) →
      |S.card * (√3 / 2 * ℓ ^ 2) - (volume D).toReal| ≤ K * J.card := by
  set v := (volume (Metric.closedBall (0 : Plane) (4 * ℓ + 3))).toReal with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have hvt : volume (Metric.closedBall (0 : Plane) (4 * ℓ + 3)) ≠ ∞ := Metric.isBounded_closedBall.measure_lt_top.ne
  refine ⟨v, hv0, fun D J hJ hD S hS => ?_⟩
  set B : Set Plane := ⋃ c ∈ J, Metric.closedBall c (4 * ℓ + 3) with hB
  have hBv : volume B ≤ ENNReal.ofReal (v * J.card) := by
    refine (measure_biUnion_finset_le J _).trans ?_
    simp_rw [Measure.addHaar_closedBall_center volume _ (4 * ℓ + 3)]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm v, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, hv,
      ENNReal.ofReal_toReal hvt]
  have h1 : fUn ℓ S ⊆ D ∪ B := fun z hz => by
    by_cases hzD : z ∈ D
    · exact Or.inl hzD
    · right
      obtain ⟨p, hp, h2⟩ := mem_iUnion₂.mp hz
      obtain ⟨x, hx, h3⟩ := (hS p).mp hp
      obtain ⟨c, hc, h4⟩ := hJ.near hx hzD
      have h5 := fdom_norm hℓ h2
      refine mem_iUnion₂.mpr ⟨c, hc, mem_closedBall_iff_norm.mpr ?_⟩
      have h6 : ‖z - x‖ ≤ 2 * ℓ + 1 := (norm_sub_le_norm_sub_add_norm_sub z (triPoint ℓ p) x).trans (add_le_add h5 h3)
      refine (norm_sub_le_norm_sub_add_norm_sub z x c).trans ?_
      rw [norm_sub_rev x z] at h4
      linarith
  have h2 : D ⊆ fUn ℓ S ∪ B := fun z hz => by
    by_cases hzD : z ∈ fUn ℓ S
    · exact Or.inl hzD
    · right
      set p : Site := (⌊(z 0 - z 1 / √3) / ℓ⌋, ⌊z 1 / (√3 / 2 * ℓ)⌋) with hp
      have h3 : z - triPoint ℓ p ∈ fdom ℓ := (mem_fdom_iff hℓ z p).mpr hp
      have h4 : triPoint ℓ p ∉ D := fun h => hzD (mem_iUnion₂.mpr ⟨p, (hS p).mpr ⟨_, h, by rw [sub_self, norm_zero]; exact zero_le_one⟩, h3⟩)
      obtain ⟨c, hc, h5⟩ := hJ.near hz h4
      exact mem_iUnion₂.mpr ⟨c, hc, mem_closedBall_iff_norm.mpr (h5.trans (by linarith [fdom_norm hℓ h3]))⟩
  have hK : 0 ≤ v * J.card := by positivity
  have hS0 : 0 ≤ S.card * (√3 / 2 * ℓ ^ 2) := by positivity
  have e1 : volume D = ENNReal.ofReal (volume D).toReal := (ENNReal.ofReal_toReal hD.measure_lt_top.ne).symm
  have h3 : S.card * (√3 / 2 * ℓ ^ 2) ≤ (volume D).toReal + v * J.card := by
    refine (ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg hK)).mp ?_
    rw [← volume_fUn hℓ, ENNReal.ofReal_add ENNReal.toReal_nonneg hK, ← e1]
    exact (measure_mono h1).trans ((measure_union_le _ _).trans (add_le_add le_rfl hBv))
  have h4 : (volume D).toReal ≤ S.card * (√3 / 2 * ℓ ^ 2) + v * J.card := by
    refine (ENNReal.ofReal_le_ofReal_iff (add_nonneg hS0 hK)).mp ?_
    rw [ENNReal.ofReal_add hS0 hK, ← volume_fUn hℓ, ← e1]
    exact (measure_mono h2).trans ((measure_union_le _ _).trans (add_le_add le_rfl hBv))
  rw [abs_le]; constructor <;> linarith

open Classical in
/-- The boundary of the sites near a set with a short boundary. -/
theorem bdr_near {ℓ : ℝ} (hℓ : 0 < ℓ) {r : ℝ} (hr : 0 ≤ r) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (D : Set Plane) (J : Finset Plane), Rim D J →
    ∀ S : Finset Site, (∀ p, p ∈ S ↔ ∃ z ∈ D, ‖triPoint ℓ p - z‖ ≤ 1) → ((bdr ℓ r S).card : ℝ) ≤ K * J.card := by
  obtain ⟨K, hK, h⟩ := count_rim hℓ (show 0 ≤ r + 3 by linarith)
  refine ⟨K, hK, fun D J hJ S hS => h J _ fun p hp => ?_⟩
  obtain ⟨h1, q, hq, h2⟩ := Finset.mem_filter.mp hp
  obtain ⟨x, hx, h3⟩ := (hS p).mp h1
  have h4 : triPoint ℓ q ∉ D := fun h => hq ((hS q).mpr ⟨_, h, by rw [sub_self, norm_zero]; exact zero_le_one⟩)
  obtain ⟨c, hc, h5⟩ := hJ.near hx h4
  refine ⟨c, hc, (norm_sub_le_norm_sub_add_norm_sub _ x c).trans ?_⟩
  have h6 := norm_sub_le_norm_sub_add_norm_sub x (triPoint ℓ p) (triPoint ℓ q)
  rw [norm_sub_rev (triPoint ℓ p) x]
  have h7 := norm_sub_rev x (triPoint ℓ p)
  have h8 := norm_sub_le_norm_sub_add_norm_sub x (triPoint ℓ p) (triPoint ℓ q)
  linarith

/-- The sites near a bounded set. -/
lemma exists_sites_near {ℓ : ℝ} (hℓ : 0 < ℓ) {D : Set Plane} (hD : Bornology.IsBounded D) :
    ∃ S : Finset Site, ∀ p, p ∈ S ↔ ∃ z ∈ D, ‖triPoint ℓ p - z‖ ≤ 1 := by
  have h1 : {p : Site | ∃ z ∈ D, ‖triPoint ℓ p - z‖ ≤ 1}.Finite := by
    have h2 := finite_lattice hℓ (hD.cthickening (δ := 1)) 0
    refine h2.subset ?_
    rintro p ⟨z, hz, h3⟩
    change triPoint ℓ p + 0 ∈ Metric.cthickening 1 D
    rw [add_zero (triPoint ℓ p)]
    exact Metric.mem_cthickening_of_dist_le _ z _ _ hz (by rwa [dist_eq_norm])
  exact ⟨h1.toFinset, fun p => by rw [h1.mem_toFinset]; rfl⟩

end LJ.Low