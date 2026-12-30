import LJLow.Reduced

/-!
# Fundamental domains of sublattices

`Reps Γ S`: the finite set `S` represents `ℤ²/Γ`.  The union `fundD ℓ S` of the unit cells about the sites in `S`
is a fundamental domain of the torus.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ LowStatement

/-- `S` is a set of representatives of `ℤ²/Γ`. -/
def Reps (Γ : AddSubgroup Site) (S : Finset Site) : Prop := ∀ p : Site, ∃! s, s ∈ S ∧ s - p ∈ Γ

/-! ### Representatives in a parallelogram -/

lemma existsUnique_Ico (y : ℝ) : ∃! k : ℤ, y + k ∈ Ico (0 : ℝ) 1 := by
  refine ⟨-⌊y⌋, ⟨?_, ?_⟩, fun k hk => ?_⟩
  · push_cast; linarith [Int.floor_le y]
  · push_cast; linarith [Int.lt_floor_add_one y]
  · have : ⌊y⌋ = -k := by
      rw [Int.floor_eq_iff]; push_cast
      constructor <;> linarith [hk.1, hk.2]
    omega

lemma pgram_fund {g h : Plane} (hi : LinearIndependent ℝ ![g, h]) (x : Plane) :
    ∃! z : ℤ × ℤ, x + ((z.1 : ℝ) • g + (z.2 : ℝ) • h) ∈ pgram g h := by
  have hpair := LinearIndependent.pair_iff.mp hi
  let B : Module.Basis (Fin 2) ℝ Plane := basisOfLinearIndependentOfCardEqFinrank hi (by simp)
  have hB : ⇑B = ![g, h] := coe_basisOfLinearIndependentOfCardEqFinrank hi _
  obtain ⟨a, b, hx⟩ : ∃ a b : ℝ, x = a • g + b • h := by
    have h1 := B.sum_equivFun x
    rw [Fin.sum_univ_two, hB] at h1
    exact ⟨_, _, h1.symm⟩
  have key : ∀ z : ℤ × ℤ, x + ((z.1 : ℝ) • g + (z.2 : ℝ) • h) ∈ pgram g h ↔ a + z.1 ∈ Ico (0 : ℝ) 1 ∧ b + z.2 ∈ Ico (0 : ℝ) 1 := by
    intro z
    have e : x + ((z.1 : ℝ) • g + (z.2 : ℝ) • h) = (a + z.1) • g + (b + z.2) • h := by rw [hx]; module
    rw [e]
    constructor
    · rintro ⟨s, t, hs, ht, h1⟩
      have h2 := hpair (a + z.1 - s) (b + z.2 - t) (by
        have : (a + z.1 - s) • g + (b + z.2 - t) • h = ((a + z.1) • g + (b + z.2) • h) - (s • g + t • h) := by module
        rw [this, h1, sub_self])
      rw [sub_eq_zero.mp h2.1, sub_eq_zero.mp h2.2]
      exact ⟨hs, ht⟩
    · rintro ⟨h1, h2⟩
      exact ⟨_, _, h1, h2, rfl⟩
  obtain ⟨i, hi1, hi2⟩ := existsUnique_Ico a
  obtain ⟨j, hj1, hj2⟩ := existsUnique_Ico b
  refine ⟨(i, j), (key _).mpr ⟨hi1, hj1⟩, fun z hz => ?_⟩
  have := (key z).mp hz
  exact Prod.ext (hi2 _ this.1) (hj2 _ this.2)

lemma tri_comb (ℓ : ℝ) (i j : ℤ) (g h : Site) :
    triPoint ℓ (i • g + j • h) = (i : ℝ) • triPoint ℓ g + (j : ℝ) • triPoint ℓ h := by
  unfold triPoint
  ext k
  fin_cases k <;> simp <;> ring

lemma card_reps {Γ : AddSubgroup Site} {S : Finset Site} (h : Reps Γ S) : S.card = Γ.index := by
  have hb : Function.Bijective (fun s : S => (QuotientAddGroup.mk s.1 : Site ⧸ Γ)) := by
    constructor
    · intro s t hst
      have h1 : -s.1 + t.1 ∈ Γ := QuotientAddGroup.eq.mp hst
      obtain ⟨u, -, hu⟩ := h s.1
      have h2 := hu s.1 ⟨s.2, by rw [sub_self]; exact Γ.zero_mem⟩
      have h3 := hu t.1 ⟨t.2, by rw [sub_eq_neg_add]; exact h1⟩
      exact Subtype.ext (h2.trans h3.symm)
    · intro q
      obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨s, ⟨hs, hsp⟩, -⟩ := h p
      refine ⟨⟨s, hs⟩, QuotientAddGroup.eq.mpr ?_⟩
      have := Γ.neg_mem hsp
      rwa [neg_sub, sub_eq_neg_add] at this
  have h1 := Nat.card_eq_of_bijective _ hb
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h1
  exact h1

/-- Representatives exist. -/
lemma exists_reps_any (Γ : AddSubgroup Site) (hΓ : Γ.index ≠ 0) : ∃ S : Finset Site, Reps Γ S := by
  classical
  have : Γ.FiniteIndex := ⟨hΓ⟩
  have : Fintype (Site ⧸ Γ) := Fintype.ofFinite _
  refine ⟨Finset.univ.image fun q : Site ⧸ Γ => q.out, fun p => ⟨(QuotientAddGroup.mk p : Site ⧸ Γ).out, ⟨?_, ?_⟩, ?_⟩⟩
  · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  · have h : (QuotientAddGroup.mk p : Site ⧸ Γ) = QuotientAddGroup.mk (QuotientAddGroup.mk p : Site ⧸ Γ).out :=
      (QuotientAddGroup.out_eq' _).symm
    have h1 := QuotientAddGroup.eq.mp h
    rwa [neg_add_eq_sub] at h1
  · rintro s ⟨hs, hsp⟩
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hs
    have h1 : (QuotientAddGroup.mk p : Site ⧸ Γ) = QuotientAddGroup.mk q.out := QuotientAddGroup.eq.mpr (by rwa [neg_add_eq_sub])
    rw [h1, QuotientAddGroup.out_eq']

/-- **Representatives with a short boundary.** -/
theorem exists_reps {ℓ : ℝ} (hℓ : 0 < ℓ) {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) : ∃ R : ℝ, ∀ Γ : AddSubgroup Site, Γ.index ≠ 0 →
    (∀ p ∈ Γ, p ≠ 0 → R ≤ ‖triPoint ℓ p‖) → ∃ S : Finset Site, Reps Γ S ∧ ((bdr ℓ r S).card : ℝ) ≤ ε * Γ.index := by
  obtain ⟨K, hK, hbd⟩ := bdr_rim hℓ hr
  refine ⟨1 + 12 * ℓ ^ 2 * (K + 1) / ε, fun Γ hΓ hR => ?_⟩
  obtain ⟨g, hg, h, hh, hg0, hh0, hd, hqq, hs⟩ := exists_reduced Γ hΓ
  have hN := index_eq Γ hg hh hd hs
  set G := triPoint ℓ g with hG
  set H := triPoint ℓ h with hH
  have hi : LinearIndependent ℝ ![G, H] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h3 : √3 ≠ 0 := by positivity
    have e0 : s * (g.1 + g.2 / 2) + t * (h.1 + h.2 / 2) = 0 := by
      have := congrFun (congrArg (fun z : Plane => z.ofLp) hst) 0
      simp [hG, hH, triPoint] at this
      have h4 : ℓ * (s * (g.1 + g.2 / 2) + t * (h.1 + h.2 / 2)) = 0 := by linarith
      exact (mul_eq_zero.mp h4).resolve_left hℓ.ne'
    have e1 : s * g.2 + t * h.2 = 0 := by
      have := congrFun (congrArg (fun z : Plane => z.ofLp) hst) 1
      simp [hG, hH, triPoint] at this
      have h4 : (ℓ * √3 / 2) * (s * g.2 + t * h.2) = 0 := by linarith
      exact (mul_eq_zero.mp h4).resolve_left (by positivity)
    have hd' : (dt g h : ℝ) ≠ 0 := by exact_mod_cast hd
    have d1 : s * (dt g h : ℝ) = 0 := by unfold dt; push_cast; linear_combination (h.2 : ℝ) * e0 - (h.1 + h.2 / 2 : ℝ) * e1
    have d2 : t * (dt g h : ℝ) = 0 := by unfold dt; push_cast; linear_combination (g.1 + g.2 / 2 : ℝ) * e1 - (g.2 : ℝ) * e0
    exact ⟨(mul_eq_zero.mp d1).resolve_right hd', (mul_eq_zero.mp d2).resolve_right hd'⟩
  have hfin : {p : Site | triPoint ℓ p ∈ pgram G H}.Finite := by
    refine (finite_sites_ball hℓ 0 (‖G‖ + ‖H‖) (by positivity)).subset ?_
    rintro p ⟨s, t, hs, ht, hp⟩
    rw [Set.mem_ofPred_eq, zero_sub, norm_neg, hp]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg hs.1]; exact mul_le_of_le_one_left (norm_nonneg _) hs.2.le
    · rw [norm_smul, Real.norm_of_nonneg ht.1]; exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  have hSm : ∀ p, p ∈ hfin.toFinset ↔ triPoint ℓ p ∈ pgram G H := fun p => hfin.mem_toFinset
  have hrep : Reps Γ hfin.toFinset := by
    intro p
    obtain ⟨z, hz, huz⟩ := pgram_fund hi (triPoint ℓ p)
    rw [hG, hH, ← tri_comb, ← triPoint_add'] at hz
    refine ⟨p + (z.1 • g + z.2 • h), ⟨(hSm _).mpr hz, ?_⟩, ?_⟩
    · rw [add_sub_cancel_left]; exact Γ.add_mem (Γ.zsmul_mem hg _) (Γ.zsmul_mem hh _)
    · rintro s ⟨hsS, hsp⟩
      obtain ⟨i, j, hij⟩ := hs _ hsp
      have e : s = p + (i • g + j • h) := by rw [← hij]; abel
      have h1 := (hSm _).mp hsS
      rw [e, triPoint_add', tri_comb] at h1
      have h2 := huz (i, j) h1
      rw [e, ← h2]
  refine ⟨_, hrep, ?_⟩
  obtain ⟨J, hJ, hrim⟩ := pgram_rim hi
  refine (hbd _ J hrim _ hSm).trans ?_
  -- the length of the boundary
  have hRg := hR g hg hg0
  have hRh := hR h hh hh0
  set R := 1 + 12 * ℓ ^ 2 * (K + 1) / ε with hRd
  have hR1 : 1 ≤ R := by rw [hRd]; have : 0 ≤ 12 * ℓ ^ 2 * (K + 1) / ε := by positivity
                         linarith
  have hNr : (Γ.index : ℝ) ^ 2 = (dt g h : ℝ) ^ 2 := by rw [hN, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have h5 : ‖G‖ * ‖H‖ ≤ ℓ ^ 2 * Γ.index := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, norm_sq_tri, norm_sq_tri, mul_pow, hNr]
    have h6 : (qf g * qf h : ℝ) ≤ (dt g h : ℝ) ^ 2 := by exact_mod_cast hqq
    have h7 : (0 : ℝ) ≤ ℓ ^ 4 := by positivity
    nlinarith
  have h6 : (J.card : ℝ) * R ≤ 12 * (‖G‖ * ‖H‖) := by
    have h7 : R * ‖H‖ ≤ ‖G‖ * ‖H‖ := mul_le_mul_of_nonneg_right hRg (norm_nonneg _)
    have h8 : ‖G‖ * R ≤ ‖G‖ * ‖H‖ := mul_le_mul_of_nonneg_left hRh (norm_nonneg _)
    have h9 : R ≤ ‖G‖ * ‖H‖ := by nlinarith
    calc (J.card : ℝ) * R ≤ (2 * (‖G‖ + ‖H‖) + 8) * R := mul_le_mul_of_nonneg_right hJ (by linarith)
      _ ≤ _ := by linarith
  have hN0 : (0 : ℝ) ≤ Γ.index := Nat.cast_nonneg _
  have h7 : 12 * ℓ ^ 2 * (K + 1) ≤ ε * R := by
    have h8 : ε * R = ε + 12 * ℓ ^ 2 * (K + 1) := by rw [hRd]; field_simp
    linarith
  have h8 : (K * J.card) * R ≤ (ε * Γ.index) * R := by
    calc (K * J.card) * R = K * (J.card * R) := by ring
      _ ≤ K * (12 * (ℓ ^ 2 * Γ.index)) := mul_le_mul_of_nonneg_left (h6.trans (by linarith)) hK
      _ = (12 * ℓ ^ 2 * K) * Γ.index := by ring
      _ ≤ (ε * R) * Γ.index := mul_le_mul_of_nonneg_right (le_trans (by nlinarith [sq_nonneg ℓ]) h7) hN0
      _ = _ := by ring
  exact le_of_mul_le_mul_right h8 (by linarith)

/-! ### The unit cell -/

/-- Coordinates with respect to the basis of the lattice. -/
noncomputable def c2 (ℓ : ℝ) (x : Plane) : ℝ := x 1 / (√3 / 2 * ℓ)

/-- Coordinates with respect to the basis of the lattice. -/
noncomputable def c1 (ℓ : ℝ) (x : Plane) : ℝ := x 0 / ℓ - c2 ℓ x / 2

/-- The unit cell about the origin. -/
def cell0 (ℓ : ℝ) : Set Plane := {x | c1 ℓ x ∈ Ico (-1 / 2 : ℝ) (1 / 2) ∧ c2 ℓ x ∈ Ico (-1 / 2 : ℝ) (1 / 2)}

/-- The union of the cells about the sites in `S`. -/
def fundD (ℓ : ℝ) (S : Finset Site) : Set Plane := {x | ∃ s ∈ S, x - triPoint ℓ s ∈ cell0 ℓ}

lemma measurable_c2 (ℓ : ℝ) : Measurable (c2 ℓ) := (measurable_coord 1).div_const _
lemma measurable_c1 (ℓ : ℝ) : Measurable (c1 ℓ) := ((measurable_coord 0).div_const _).sub ((measurable_c2 ℓ).div_const _)

lemma measurableSet_cell0 (ℓ : ℝ) : MeasurableSet (cell0 ℓ) :=
  (measurable_c1 ℓ measurableSet_Ico).inter (measurable_c2 ℓ measurableSet_Ico)

lemma measurableSet_fundD (ℓ : ℝ) (S : Finset Site) : MeasurableSet (fundD ℓ S) := by
  have : fundD ℓ S = ⋃ s ∈ S, (fun x => x - triPoint ℓ s) ⁻¹' cell0 ℓ := by ext x; simp [fundD]
  rw [this]
  exact S.measurableSet_biUnion fun s _ => (measurable_id.sub_const _) (measurableSet_cell0 ℓ)

section
variable {ℓ : ℝ} (hℓ : 0 < ℓ)
include hℓ

lemma c2_sub (x : Plane) (p : Site) : c2 ℓ (x - triPoint ℓ p) = c2 ℓ x - p.2 := by
  have h3 : √3 ≠ 0 := by positivity
  unfold c2 triPoint; simp; field_simp

lemma c1_sub (x : Plane) (p : Site) : c1 ℓ (x - triPoint ℓ p) = c1 ℓ x - p.1 := by
  unfold c1; rw [c2_sub hℓ]; unfold triPoint; simp; field_simp; ring

lemma cell0_unique (x : Plane) : ∃! p : Site, x - triPoint ℓ p ∈ cell0 ℓ := by
  have key : ∀ (y : ℝ) (k : ℤ), y - k ∈ Ico (-1 / 2 : ℝ) (1 / 2) ↔ k = ⌊y + 1 / 2⌋ := fun y k => by
    rw [eq_comm, Int.floor_eq_iff, mem_Ico]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  refine ⟨(⌊c1 ℓ x + 1 / 2⌋, ⌊c2 ℓ x + 1 / 2⌋), ?_, fun p hp => ?_⟩
  · change c1 ℓ _ ∈ _ ∧ c2 ℓ _ ∈ _
    rw [c1_sub hℓ, c2_sub hℓ]
    exact ⟨(key _ _).mpr rfl, (key _ _).mpr rfl⟩
  · obtain ⟨h1, h2⟩ := hp
    rw [c1_sub hℓ] at h1
    rw [c2_sub hℓ] at h2
    exact Prod.ext ((key _ _).mp h1) ((key _ _).mp h2)

lemma norm_sq_cell (x : Plane) : ‖x‖ ^ 2 = ℓ ^ 2 * (c1 ℓ x ^ 2 + c1 ℓ x * c2 ℓ x + c2 ℓ x ^ 2) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : √3 ≠ 0 := by positivity
  have e1 : x 1 = c2 ℓ x * (√3 / 2 * ℓ) := by unfold c2; field_simp
  have e0 : x 0 = (c1 ℓ x + c2 ℓ x / 2) * ℓ := by unfold c1; field_simp; ring
  rw [norm_two, e0, e1]
  linear_combination (c2 ℓ x ^ 2 * ℓ ^ 2 / 4) * h3

lemma cell0_norm {x : Plane} (hx : x ∈ cell0 ℓ) : ‖x‖ ≤ ℓ := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  refine le_of_sq_le_sq ?_ hℓ.le
  rw [norm_sq_cell hℓ]
  have h5 : c1 ℓ x ^ 2 + c1 ℓ x * c2 ℓ x + c2 ℓ x ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg ℓ]

lemma mem_cell0 {x : Plane} (hx : ‖x‖ ≤ ℓ / 4) : x ∈ cell0 ℓ := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  rw [norm_sq_cell hℓ, div_pow] at h1
  have h2 : c1 ℓ x ^ 2 + c1 ℓ x * c2 ℓ x + c2 ℓ x ^ 2 ≤ 1 / 16 := by
    have h3 : ℓ ^ 2 * (c1 ℓ x ^ 2 + c1 ℓ x * c2 ℓ x + c2 ℓ x ^ 2) ≤ ℓ ^ 2 * (1 / 16) := by linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have a1 : c1 ℓ x ^ 2 ≤ (1 / 3) ^ 2 := by nlinarith [sq_nonneg (c1 ℓ x + 2 * c2 ℓ x)]
  have a2 : c2 ℓ x ^ 2 ≤ (1 / 3) ^ 2 := by nlinarith [sq_nonneg (2 * c1 ℓ x + c2 ℓ x)]
  have b1 := abs_le.mp (abs_le_of_sq_le_sq a1 (by norm_num))
  have b2 := abs_le.mp (abs_le_of_sq_le_sq a2 (by norm_num))
  constructor <;> constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

variable (S : Finset Site)

lemma fundD_dist {x : Plane} {s : Site} (h : x - triPoint ℓ s ∈ cell0 ℓ) : ‖x - triPoint ℓ s‖ ≤ ℓ := cell0_norm hℓ h

lemma fundD_near {s : Site} (hs : s ∈ S) {u : Plane} (hu : ‖u‖ ≤ ℓ / 4) : triPoint ℓ s + u ∈ fundD ℓ S :=
  ⟨s, hs, by rw [add_sub_cancel_left]; exact mem_cell0 hℓ hu⟩

lemma site_fundD {p : Site} {u : Plane} (hu : ‖u‖ ≤ ℓ / 4) (h : triPoint ℓ p + u ∈ fundD ℓ S) : p ∈ S := by
  obtain ⟨s, hs, h1⟩ := h
  have h2 := (cell0_unique hℓ (triPoint ℓ p + u)).unique h1 (by rw [add_sub_cancel_left]; exact mem_cell0 hℓ hu)
  exact h2 ▸ hs

lemma fundD_bounded : Bornology.IsBounded (fundD ℓ S) := by
  have h1 : fundD ℓ S ⊆ ⋃ s ∈ S, Metric.closedBall (triPoint ℓ s) ℓ := fun x hx => by
    obtain ⟨s, hs, h⟩ := hx
    exact mem_iUnion₂.mpr ⟨s, hs, mem_closedBall_iff_norm.mpr (cell0_norm hℓ h)⟩
  exact ((Bornology.isBounded_biUnion S.finite_toSet).mpr fun s _ => Metric.isBounded_closedBall).subset h1

lemma volume_fundD : volume (fundD ℓ S) ≤ ENNReal.ofReal (S.card * (volume (Metric.closedBall (0 : Plane) ℓ)).toReal) := by
  have h1 : fundD ℓ S ⊆ ⋃ s ∈ S, Metric.closedBall (triPoint ℓ s) ℓ := fun x hx => by
    obtain ⟨s, hs, h⟩ := hx
    exact mem_iUnion₂.mpr ⟨s, hs, mem_closedBall_iff_norm.mpr (cell0_norm hℓ h)⟩
  refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans (le_of_eq ?_))
  simp_rw [Measure.addHaar_closedBall_center]
  rw [Finset.sum_const, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_toReal measure_closedBall_lt_top.ne, nsmul_eq_mul]

lemma bsq_fundD {M : ℝ} (hM : 0 < M) : bsq (fundD ℓ S) M ≤
    (bdr ℓ (2 * ℓ + 3 / 2 * M) S).card * (⌈2 * ℓ / M⌉₊ + 2) ^ 2 := by
  classical
  refine bsq_le hM _ (triPoint ℓ) hℓ.le fun z hz => ?_
  obtain ⟨⟨x, hx, s, hs, h3⟩, h2⟩ := hz
  obtain ⟨y, hy, hyS⟩ := Set.not_subset.mp h2
  have h4 := cell0_norm hℓ h3
  obtain ⟨p, hp, -⟩ := cell0_unique hℓ y
  have hpS : p ∉ S := fun h => hyS ⟨p, h, hp⟩
  refine ⟨s, Finset.mem_filter.mpr ⟨hs, p, hpS, ?_⟩, x, hx, mem_closedBall_iff_norm.mpr h4⟩
  have h5 := cell0_norm hℓ hp
  have h6 := gsq_diam hM hx hy
  have e : triPoint ℓ s - triPoint ℓ p = -(x - triPoint ℓ s) + (x - y) + (y - triPoint ℓ p) := by abel
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [norm_neg]
  linarith

/-- The cells about a set of representatives form a fundamental domain. -/
lemma fundD_unique {Γ : AddSubgroup Site} (hS : Reps Γ S) (x : Plane) : ∃! p : Site, p ∈ Γ ∧ x + triPoint ℓ p ∈ fundD ℓ S := by
  obtain ⟨q, hq, huq⟩ := cell0_unique hℓ x
  obtain ⟨s, ⟨hs, hsq⟩, hus⟩ := hS q
  refine ⟨s - q, ⟨hsq, s, hs, ?_⟩, ?_⟩
  · rw [triPoint_sub', show x + (triPoint ℓ s - triPoint ℓ q) - triPoint ℓ s = x - triPoint ℓ q by abel]
    exact hq
  · rintro p ⟨hp, t, ht, h1⟩
    have h2 : t - p = q := huq (t - p) (by
      change x - triPoint ℓ (t - p) ∈ cell0 ℓ
      rw [triPoint_sub', show x - (triPoint ℓ t - triPoint ℓ p) = x + triPoint ℓ p - triPoint ℓ t by abel]
      exact h1)
    have h3 : t = s := hus t ⟨ht, by rw [← h2, sub_sub_cancel]; exact hp⟩
    rw [← h2, ← h3, sub_sub_cancel]

end

/-! ### Change of the fundamental domain -/

/-- Translations by lattice vectors. -/
noncomputable def shiftHom (ℓ : ℝ) (N : ℕ) (Γ : AddSubgroup Site) : (Fin N → Γ) →+ (Fin N → Plane) where
  toFun γ i := triPoint ℓ (γ i).1
  map_zero' := by funext i; exact triPoint_zero' ℓ
  map_add' γ γ' := by funext i; exact triPoint_add' ℓ _ _

lemma confs_fund {ℓ : ℝ} {N : ℕ} {Γ : AddSubgroup Site} {D : Set Plane} (hD : MeasurableSet D)
    (h : ∀ x : Plane, ∃! p : Site, p ∈ Γ ∧ x + triPoint ℓ p ∈ D) :
    IsAddFundamentalDomain (shiftHom ℓ N Γ).range {x : Fin N → Plane | ∀ i, x i ∈ D} volume := by
  refine IsAddFundamentalDomain.mk' (measurableSet_pi hD).nullMeasurableSet fun x => ?_
  choose p hp hu using fun i => h (x i)
  refine ⟨⟨shiftHom ℓ N Γ fun i => ⟨p i, (hp i).1⟩, ⟨_, rfl⟩⟩, fun i => ?_, ?_⟩
  · change triPoint ℓ (p i) + x i ∈ D
    rw [add_comm]; exact (hp i).2
  · rintro ⟨_, γ, rfl⟩ hγ
    refine Subtype.ext (funext fun i => ?_)
    have h1 : triPoint ℓ (γ i).1 + x i ∈ D := hγ i
    rw [add_comm] at h1
    exact congrArg (triPoint ℓ) (hu i _ ⟨(γ i).2, h1⟩)

/-- Integrals of periodic functions do not depend on the fundamental domain. -/
theorem lint_fund {ℓ : ℝ} {N : ℕ} {Γ : AddSubgroup Site} {D D' : Set Plane} (hD : MeasurableSet D) (hD' : MeasurableSet D')
    (h : ∀ x : Plane, ∃! p : Site, p ∈ Γ ∧ x + triPoint ℓ p ∈ D)
    (h' : ∀ x : Plane, ∃! p : Site, p ∈ Γ ∧ x + triPoint ℓ p ∈ D') {F : (Fin N → Plane) → ℝ≥0∞}
    (hF : ∀ (γ : Fin N → Γ) (x : Fin N → Plane), F (fun i => x i + triPoint ℓ (γ i).1) = F x) :
    ∫⁻ x in {x : Fin N → Plane | ∀ i, x i ∈ D}, F x = ∫⁻ x in {x : Fin N → Plane | ∀ i, x i ∈ D'}, F x := by
  have : Countable (shiftHom ℓ N Γ).range := (Set.countable_range (shiftHom ℓ N Γ)).to_subtype
  refine (confs_fund hD h).setLIntegral_eq (confs_fund hD' h') F ?_
  rintro ⟨_, γ, rfl⟩ x
  refine (congrArg F ?_).trans (hF γ x)
  funext i
  exact add_comm _ _

lemma volume_fund {ℓ : ℝ} {Γ : AddSubgroup Site} {D D' : Set Plane} (hD : MeasurableSet D) (hD' : MeasurableSet D')
    (h : ∀ x : Plane, ∃! p : Site, p ∈ Γ ∧ x + triPoint ℓ p ∈ D)
    (h' : ∀ x : Plane, ∃! p : Site, p ∈ Γ ∧ x + triPoint ℓ p ∈ D') : volume D = volume D' := by
  have h1 := lint_fund (N := 1) hD hD' h h' (F := fun _ => 1) fun _ _ => rfl
  rw [setLIntegral_one, setLIntegral_one, volume_pi_const, volume_pi_const] at h1
  simpa using h1

end LJ.Low