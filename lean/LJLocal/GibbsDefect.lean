import LJLocal.GibbsDelta
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace LJ.Local

open LJ

variable {P : Measure Config} {β μ t R ε : ℝ}

/-! ### Measurability -/

/-- The orthogonal group of the plane. -/
abbrev OG := {Q : Plane →L[ℝ] Plane // ∀ v, ‖Q v‖ = ‖v‖}

instance : Nonempty OG := ⟨⟨ContinuousLinearMap.id ℝ Plane, fun _ => rfl⟩⟩

instance : CompactSpace OG := by
  haveI : ProperSpace (Plane →L[ℝ] Plane) := FiniteDimensional.proper ℝ _
  refine isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
  · have h : {Q : Plane →L[ℝ] Plane | ∀ v, ‖Q v‖ = ‖v‖} = ⋂ v, {Q | ‖Q v‖ = ‖v‖} := by
      ext Q; simp
    change IsClosed {Q : Plane →L[ℝ] Plane | ∀ v, ‖Q v‖ = ‖v‖}
    rw [h]
    exact isClosed_iInter fun v => isClosed_eq
      (continuous_norm.comp (ContinuousLinearMap.apply ℝ Plane v).continuous) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Plane →L[ℝ] Plane)) (r := 1)).subset fun Q hQ => ?_
    rw [mem_closedBall_zero_iff]
    refine Q.opNorm_le_bound zero_le_one fun v => ?_
    rw [one_mul]; exact (hQ v).le

/-- The lattice points used in the definition of regular points. -/
noncomputable def shF (R : ℝ) : Finset (ℤ × ℤ) :=
  (show {p : ℤ × ℤ | ‖triPoint aLJ p‖ ≤ R + aLJ}.Finite by
    have h := finite_lattice aLJ_pos (A := Metric.closedBall 0 (R + aLJ))
      Metric.isBounded_closedBall 0
    simpa only [add_zero, mem_closedBall_zero_iff] using h).toFinset

lemma mem_shF {p : ℤ × ℤ} : p ∈ shF R ↔ ‖triPoint aLJ p‖ ≤ R + aLJ := by
  unfold shF; rw [Set.Finite.mem_toFinset]; rfl

/-- Regularity of `x` for a fixed isometry and tolerance `δ`, after scaling with `c`. -/
def GT (c R : ℝ) (S : Config) (x : Plane) (Q : OG) (δ : ℝ) : Prop :=
  ∃ π : ℤ × ℤ → Plane,
    (∀ p ∈ shF R, π p ∈ S.1 ∧ ‖c • π p - c • x - Q.1 (triPoint aLJ p)‖ ≤ δ) ∧
    ∀ y ∈ S.1, ‖c • y - c • x‖ ≤ R → ∃ p ∈ shF R, π p = y

lemma good_iff_GT {c : ℝ} (S : Config) {x : Plane} (hx : x ∈ S.1) :
    Good R ε (fun y : S.1 => c • (y : Plane)) ⟨x, hx⟩ ↔ ∃ Q, GT c R S x Q (min ε (aLJ / 4)) := by
  classical
  constructor
  · rintro ⟨Q, π, h1, h2⟩
    refine ⟨⟨Q.toLinearIsometry.toContinuousLinearMap, fun v => Q.norm_map v⟩, fun p => (π p).1,
      fun p hp => ⟨(π p).2, h1 p (mem_shF.mp hp)⟩, fun y hy hyR => ?_⟩
    obtain ⟨p, hp, hpy⟩ := h2 ⟨y, hy⟩ hyR
    exact ⟨p, mem_shF.mpr hp, congrArg Subtype.val hpy⟩
  · rintro ⟨Q, π, h1, h2⟩
    let Q' : Plane →ₗᵢ[ℝ] Plane := ⟨Q.1.toLinearMap, Q.2⟩
    refine ⟨Q'.toLinearIsometryEquiv rfl, fun p => if h : π p ∈ S.1 then ⟨π p, h⟩ else ⟨x, hx⟩,
      fun p hp => ?_, fun y hy => ?_⟩
    · obtain ⟨h3, h4⟩ := h1 p (mem_shF.mpr hp)
      dsimp only
      rw [dif_pos h3]
      exact h4
    · obtain ⟨p, hp, hpy⟩ := h2 y.1 y.2 hy
      refine ⟨p, mem_shF.mp hp, ?_⟩
      dsimp only
      rw [dif_pos (h1 p hp).1]
      exact Subtype.ext hpy

/-- The tolerances. -/
noncomputable def tol (ε : ℝ) (k : ℕ) : ℝ := min ε (aLJ / 4) + aLJ / 8 * (1 / ((k : ℝ) + 1))

lemma tol_lt (ε : ℝ) (k : ℕ) : tol ε k < aLJ / 2 := by
  have ha := aLJ_pos
  have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have h2 := min_le_right ε (aLJ / 4)
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ aLJ / 8 by linarith)
  unfold tol; linarith

lemma tendsto_tol (ε : ℝ) : Tendsto (tol ε) atTop (𝓝 (min ε (aLJ / 4))) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (aLJ / 8)
  have h2 := h.const_add (min ε (aLJ / 4))
  rwa [mul_zero, add_zero] at h2

/-- Compactness: countably many isometries suffice. -/
lemma exists_GT_iff {c : ℝ} (hc : 0 < c) (hR : 0 < R) (S : Config) (x : Plane) :
    (∃ Q, GT c R S x Q (min ε (aLJ / 4))) ↔
      ∀ k : ℕ, ∃ j : ℕ, GT c R S x (TopologicalSpace.denseSeq OG j) (tol ε k) := by
  classical
  have ha := aLJ_pos
  constructor
  · rintro ⟨Q, π, h1, h2⟩ k
    set η := aLJ / 8 * (1 / ((k : ℝ) + 1)) / (R + aLJ) with hη
    have hη0 : 0 < η := by positivity
    obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq OG).exists_dist_lt Q hη0
    refine ⟨j, π, fun p hp => ⟨(h1 p hp).1, ?_⟩, h2⟩
    set Q' := TopologicalSpace.denseSeq OG j with hQ'
    have h3 := (h1 p hp).2
    have h4 : ‖(Q.1 - Q'.1) (triPoint aLJ p)‖ ≤ η * (R + aLJ) := by
      refine ((Q.1 - Q'.1).le_opNorm _).trans ?_
      refine mul_le_mul ?_ (mem_shF.mp hp) (norm_nonneg _) hη0.le
      rw [← dist_eq_norm]; exact hj.le
    have h5 : η * (R + aLJ) = aLJ / 8 * (1 / ((k : ℝ) + 1)) := by
      rw [hη, div_mul_cancel₀ _ (by positivity)]
    have e : c • π p - c • x - Q'.1 (triPoint aLJ p) =
        (c • π p - c • x - Q.1 (triPoint aLJ p)) + (Q.1 - Q'.1) (triPoint aLJ p) := by
      rw [ContinuousLinearMap.sub_apply]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    unfold tol; linarith
  · intro h
    choose j π h1 h2 using h
    set r := (R + 2 * aLJ) / c + ‖x‖ with hr
    have hmem : ∀ k, ∀ p ∈ shF R, π k p ∈ S.trace r := by
      intro k p hp
      obtain ⟨h3, h4⟩ := h1 k p hp
      refine S.mem_trace.mpr ⟨h3, ?_⟩
      have h5 := norm_le_norm_add_norm_sub' (c • π k p - c • x)
        ((TopologicalSpace.denseSeq OG (j k)).1 (triPoint aLJ p))
      rw [(TopologicalSpace.denseSeq OG (j k)).2] at h5
      have h6 := mem_shF.mp hp
      have h7 := tol_lt ε k
      have h8 : ‖c • (π k p - x)‖ ≤ R + 2 * aLJ := by rw [smul_sub]; linarith
      rw [norm_smul, Real.norm_of_nonneg hc.le, ← le_div_iff₀' hc] at h8
      have h9 := norm_le_norm_add_norm_sub' (π k p) x
      rw [hr]; linarith
    set ψ : ℕ → (shF R → S.trace r) := fun k p => ⟨π k p.1, hmem k p.1 p.2⟩ with hψ
    obtain ⟨⟨Q, ψ0⟩, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq
      fun k => (TopologicalSpace.denseSeq OG (j k), ψ k)
    have hl1 := (continuous_fst.tendsto (Q, ψ0)).comp hlim
    have hl2 := (continuous_snd.tendsto (Q, ψ0)).comp hlim
    have hev : ∀ᶠ k in atTop, ψ (φ k) = ψ0 := by
      rw [nhds_discrete, tendsto_pure] at hl2
      exact hl2
    refine ⟨Q, fun p => if hp : p ∈ shF R then (ψ0 ⟨p, hp⟩).1 else x, fun p hp => ?_,
      fun y hy hyR => ?_⟩
    · dsimp only
      rw [dif_pos hp]
      refine ⟨(S.mem_trace.mp (ψ0 ⟨p, hp⟩).2).1, ?_⟩
      have hQ : Tendsto (fun k => (TopologicalSpace.denseSeq OG (j (φ k))).1 (triPoint aLJ p)) atTop
          (𝓝 (Q.1 (triPoint aLJ p))) :=
        (((ContinuousLinearMap.apply ℝ Plane (triPoint aLJ p)).continuous.comp
          continuous_subtype_val).tendsto Q).comp hl1
      have ht1 : Tendsto (fun k => ‖c • (ψ0 ⟨p, hp⟩).1 - c • x -
          (TopologicalSpace.denseSeq OG (j (φ k))).1 (triPoint aLJ p)‖) atTop
          (𝓝 ‖c • (ψ0 ⟨p, hp⟩).1 - c • x - Q.1 (triPoint aLJ p)‖) :=
        (tendsto_const_nhds.sub hQ).norm
      refine le_of_tendsto_of_tendsto ht1 ((tendsto_tol ε).comp hφ.tendsto_atTop) ?_
      filter_upwards [hev] with k hk
      have h3 := (h1 (φ k) p hp).2
      have h4 : (ψ0 ⟨p, hp⟩).1 = π (φ k) p := by rw [← hk]
      rw [h4]; exact h3
    · obtain ⟨k, hk⟩ := hev.exists
      obtain ⟨p, hp, hpy⟩ := h2 (φ k) y hy hyR
      refine ⟨p, hp, ?_⟩
      dsimp only
      rw [dif_pos hp, ← hk]
      exact hpy

/-- The ball around the lattice point `p`, seen from `x`. -/
def nbhd (c : ℝ) (Q : OG) (δ : ℝ) (p : ℤ × ℤ) (x : Plane) : Set Plane :=
  {y | ‖c • y - c • x - Q.1 (triPoint aLJ p)‖ ≤ δ}

lemma measurable_scaled (c : ℝ) :
    Measurable fun q : (Config × Plane) × Plane => c • q.2 - c • q.1.2 :=
  (measurable_snd.const_smul c).sub ((measurable_snd.comp measurable_fst).const_smul c)

lemma measurableSet_nbhd (c : ℝ) (Q : OG) (δ : ℝ) (p : ℤ × ℤ) :
    MeasurableSet {q : (Config × Plane) × Plane | q.2 ∈ nbhd c Q δ p q.1.2} :=
  measurableSet_le ((measurable_scaled c).sub_const _).norm measurable_const

lemma measurableSet_disc (c R : ℝ) :
    MeasurableSet {q : (Config × Plane) × Plane | ‖c • q.2 - c • q.1.2‖ ≤ R} :=
  measurableSet_le (measurable_scaled c).norm measurable_const

namespace Config

lemma meas_ne_zero_iff (S : Config) (B : Set Plane) : S.meas B ≠ 0 ↔ ∃ y ∈ S.1, y ∈ B := by
  rw [meas, Measure.restrict_apply' S.measurableSet_carrier, Ne, Measure.count_eq_zero_iff,
    ← Ne, ← nonempty_iff_ne_empty]
  exact ⟨fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩, fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩⟩

lemma meas_le_one_iff (S : Config) (B : Set Plane) :
    S.meas B ≤ 1 ↔ ∀ y ∈ S.1, y ∈ B → ∀ z ∈ S.1, z ∈ B → y = z := by
  classical
  rw [meas, Measure.restrict_apply' S.measurableSet_carrier]
  constructor
  · intro h y hy hyB z hz hzB
    by_contra hne
    have h1 : (({y, z} : Finset Plane) : Set Plane) ⊆ B ∩ S.1 := by
      intro w hw
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hw) with rfl | hw
      · exact ⟨hyB, hy⟩
      · rw [Finset.mem_singleton.mp hw]; exact ⟨hzB, hz⟩
    have h2 := (measure_mono (μ := Measure.count) h1).trans h
    rw [Measure.count_apply_finset, Finset.card_pair hne] at h2
    norm_num at h2
  · intro h
    rcases (B ∩ S.1).eq_empty_or_nonempty with he | ⟨y, hyB, hy⟩
    · rw [he, measure_empty]; exact zero_le
    · have h1 : B ∩ S.1 ⊆ {y} := fun z hz => h z hz.2 hz.1 y hy hyB
      refine (measure_mono h1).trans ?_
      rw [Measure.count_singleton]

end Config

/-- For small tolerance, regularity is a condition on numbers of points. -/
lemma GT_iff {c : ℝ} (S : Config) (x : Plane) (Q : OG) {δ : ℝ} (hδ : δ < aLJ / 2) :
    GT c R S x Q δ ↔ (∀ p ∈ shF R, S.meas (nbhd c Q δ p x) ≠ 0) ∧
      ¬ S.meas {y | ‖c • y - c • x‖ ≤ R ∧ ∀ p ∈ shF R, y ∉ nbhd c Q δ p x} ≠ 0 ∧
      ∀ p ∈ shF R, S.meas {y | y ∈ nbhd c Q δ p x ∧ ‖c • y - c • x‖ ≤ R} ≤ 1 := by
  classical
  have ha := aLJ_pos
  -- the balls are disjoint
  have hdis : ∀ p q y, y ∈ nbhd c Q δ p x → y ∈ nbhd c Q δ q x → p = q := by
    intro p q y hp hq
    by_contra hne
    have h1 : ‖Q.1 (triPoint aLJ p) - Q.1 (triPoint aLJ q)‖ ≤ δ + δ := by
      have e : Q.1 (triPoint aLJ p) - Q.1 (triPoint aLJ q) =
          (c • y - c • x - Q.1 (triPoint aLJ q)) - (c • y - c • x - Q.1 (triPoint aLJ p)) := by abel
      rw [e]
      exact (norm_sub_le _ _).trans (add_le_add hq hp)
    rw [← map_sub, Q.2, triPoint_sub] at h1
    have h2 := norm_triPoint_ge ha ⟨p - q, sub_ne_zero.mpr hne⟩
    linarith
  simp only [Config.meas_ne_zero_iff, Config.meas_le_one_iff]
  constructor
  · rintro ⟨π, h1, h2⟩
    refine ⟨fun p hp => ⟨π p, h1 p hp⟩, ?_, ?_⟩
    · rintro ⟨y, hy, hyR, hyn⟩
      obtain ⟨p, hp, rfl⟩ := h2 y hy hyR
      exact hyn p hp (h1 p hp).2
    · rintro p hp y hy ⟨hyp, hyR⟩ z hz ⟨hzp, hzR⟩
      obtain ⟨q, hq, rfl⟩ := h2 y hy hyR
      obtain ⟨q', hq', rfl⟩ := h2 z hz hzR
      rw [hdis q p _ (h1 q hq).2 hyp, hdis q' p _ (h1 q' hq').2 hzp]
  · rintro ⟨h1, h2, h3⟩
    have hex : ∀ p, ∃ y, p ∈ shF R → (y ∈ S.1 ∧ y ∈ nbhd c Q δ p x) ∧
        ∀ z ∈ S.1, z ∈ nbhd c Q δ p x → ‖c • z - c • x‖ ≤ R → y = z := by
      intro p
      by_cases hp : p ∈ shF R
      · by_cases h4 : ∃ y ∈ S.1, y ∈ nbhd c Q δ p x ∧ ‖c • y - c • x‖ ≤ R
        · obtain ⟨y, hy, hyp, hyR⟩ := h4
          exact ⟨y, fun _ => ⟨⟨hy, hyp⟩, fun z hz hzp hzR => h3 p hp y hy ⟨hyp, hyR⟩ z hz ⟨hzp, hzR⟩⟩⟩
        · obtain ⟨y, hy, hyp⟩ := h1 p hp
          exact ⟨y, fun _ => ⟨⟨hy, hyp⟩, fun z hz hzp hzR => absurd ⟨z, hz, hzp, hzR⟩ h4⟩⟩
      · exact ⟨x, fun h => absurd h hp⟩
    choose π hπ using hex
    refine ⟨π, fun p hp => (hπ p hp).1, fun y hy hyR => ?_⟩
    have h4 : ∃ p ∈ shF R, y ∈ nbhd c Q δ p x := by
      by_contra h5
      push Not at h5
      exact h2 ⟨y, hy, hyR, h5⟩
    obtain ⟨p, hp, hyp⟩ := h4
    exact ⟨p, hp, (hπ p hp).2 y hy hyp hyR⟩

lemma measurableSet_GT (c R : ℝ) (Q : OG) {δ : ℝ} (hδ : δ < aLJ / 2) :
    MeasurableSet {q : Config × Plane | GT c R q.1 q.2 Q δ} := by
  have e : {q : Config × Plane | GT c R q.1 q.2 Q δ} =
      (⋂ p ∈ shF R, {q : Config × Plane | q.1.meas (nbhd c Q δ p q.2) ≠ 0}) ∩
      ({q : Config × Plane | q.1.meas {y | ‖c • y - c • q.2‖ ≤ R ∧
        ∀ p ∈ shF R, y ∉ nbhd c Q δ p q.2} ≠ 0}ᶜ ∩
      ⋂ p ∈ shF R, {q : Config × Plane |
        q.1.meas {y | y ∈ nbhd c Q δ p q.2 ∧ ‖c • y - c • q.2‖ ≤ R} ≤ 1}) := by
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
    exact GT_iff q.1 q.2 Q hδ
  rw [e]
  have m1 : ∀ p, Measurable fun q : Config × Plane => q.1.meas (nbhd c Q δ p q.2) := fun p =>
    Config.measurable_meas_set (B := fun q : Config × Plane => nbhd c Q δ p q.2) measurable_fst
      (measurableSet_nbhd c Q δ p)
  have m2 : Measurable fun q : Config × Plane => q.1.meas {y | ‖c • y - c • q.2‖ ≤ R ∧
      ∀ p ∈ shF R, y ∉ nbhd c Q δ p q.2} := by
    refine Config.measurable_meas_set (B := fun q : Config × Plane => {y | ‖c • y - c • q.2‖ ≤ R ∧
      ∀ p ∈ shF R, y ∉ nbhd c Q δ p q.2}) measurable_fst ?_
    have e2 : {q : (Config × Plane) × Plane | q.2 ∈ {y | ‖c • y - c • q.1.2‖ ≤ R ∧
        ∀ p ∈ shF R, y ∉ nbhd c Q δ p q.1.2}} =
        {q : (Config × Plane) × Plane | ‖c • q.2 - c • q.1.2‖ ≤ R} ∩
          ⋂ p ∈ shF R, {q : (Config × Plane) × Plane | q.2 ∈ nbhd c Q δ p q.1.2}ᶜ := by
      ext q; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
    rw [e2]
    exact (measurableSet_disc c R).inter
      (Finset.measurableSet_biInter _ fun p _ => (measurableSet_nbhd c Q δ p).compl)
  have m3 : ∀ p, Measurable fun q : Config × Plane =>
      q.1.meas {y | y ∈ nbhd c Q δ p q.2 ∧ ‖c • y - c • q.2‖ ≤ R} := fun p =>
    Config.measurable_meas_set
      (B := fun q : Config × Plane => {y | y ∈ nbhd c Q δ p q.2 ∧ ‖c • y - c • q.2‖ ≤ R})
      measurable_fst ((measurableSet_nbhd c Q δ p).inter (measurableSet_disc c R))
  have n0 : ∀ f : Config × Plane → ℝ≥0∞, Measurable f → MeasurableSet {q | f q ≠ 0} :=
    fun f hf => (hf (measurableSet_singleton 0)).compl
  exact (Finset.measurableSet_biInter _ fun p _ => n0 _ (m1 p)).inter ((n0 _ m2).compl.inter
    (Finset.measurableSet_biInter _ fun p _ => measurableSet_le (m3 p) measurable_const))

/-- The set of the pairs `(S, x)` such that `x` is a defective point of `S` is measurable. -/
theorem measurableSet_defect (ht : 1 ≤ t) (hR : 0 < R) :
    MeasurableSet {q : Config × Plane | DefectAt t R ε q.1 q.2} := by
  have hc : 0 < aLJ / spc t := div_pos aLJ_pos (spc_pos ht)
  have e : {q : Config × Plane | DefectAt t R ε q.1 q.2} =
      {q : Config × Plane | q.1.meas {q.2} ≠ 0} ∩
        (⋂ k : ℕ, ⋃ j : ℕ, {q : Config × Plane |
          GT (aLJ / spc t) R q.1 q.2 (TopologicalSpace.denseSeq OG j) (tol ε k)})ᶜ := by
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, mem_compl_iff,
      Config.meas_ne_zero_iff, mem_singleton_iff, exists_eq_right]
    rw [← exists_GT_iff hc hR]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => h2 ((good_iff_GT q.1 h1).mpr h)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => h2 ((good_iff_GT q.1 h1).mp h)⟩
  rw [e]
  have m1 : Measurable fun q : Config × Plane => q.1.meas {q.2} :=
    Config.measurable_meas_set (B := fun q : Config × Plane => {q.2}) measurable_fst
      (measurableSet_eq_fun measurable_snd (measurable_snd.comp measurable_fst))
  exact (m1 (measurableSet_singleton 0)).compl.inter (MeasurableSet.iInter fun k =>
    MeasurableSet.iUnion fun j => measurableSet_GT _ _ _ (tol_lt ε k)).compl

/-! ### The density of the defective points -/

lemma GT_shift {c : ℝ} {S : Config} {x : Plane} {Q : OG} {δ : ℝ} (h : GT c R S x Q δ) (z : Plane) :
    GT c R (S.shift z) (x + z) Q δ := by
  obtain ⟨π, h1, h2⟩ := h
  have e : ∀ y, c • (y + z) - c • (x + z) = c • y - c • x := fun y => by
    rw [smul_add, smul_add]; abel
  refine ⟨fun p => π p + z, fun p hp => ⟨S.mem_shift.mpr (h1 p hp).1, ?_⟩, fun y hy hyR => ?_⟩
  · dsimp only
    rw [e]; exact (h1 p hp).2
  · obtain ⟨w, hw, rfl⟩ := hy
    dsimp only at hyR ⊢
    rw [e] at hyR
    obtain ⟨p, hp, hpw⟩ := h2 w hw hyR
    exact ⟨p, hp, by rw [hpw]⟩


end LJ.Local
