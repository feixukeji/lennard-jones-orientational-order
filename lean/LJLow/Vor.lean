import LJLow.Cover
import LJLow.LowerB
import LJLow.StatementThermo

/-!
# Unions of Voronoi cells

Measurability, volume and the squares of the grid which meet the boundary of a union of Voronoi cells.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ LowStatement

/-- The number of squares of the grid which meet a ball. -/
lemma ncard_gsq_ball {M : ℝ} (hM : 0 < M) (c : Plane) (R : ℝ) (hR : 0 ≤ R) :
    {z : Site | (gsq M z ∩ Metric.closedBall c R).Nonempty}.Finite ∧
      {z : Site | (gsq M z ∩ Metric.closedBall c R).Nonempty}.ncard ≤ (⌈2 * R / M⌉₊ + 2) ^ 2 := by
  have key : ∀ (i : Fin 2) (x : Plane) (k : ℤ), ‖x - c‖ ≤ R → (M * k ≤ x i ∧ x i < M * k + M) →
      k ∈ Finset.Ico (⌊(c i - R) / M⌋) (⌊(c i - R) / M⌋ + (⌈2 * R / M⌉₊ + 2 : ℕ)) := by
    intro i x k hx hk
    have h1 := abs_le.mp ((Ker.abs_coord_le (x - c) i).trans hx)
    have h2 : (x - c) i = x i - c i := rfl
    rw [h2] at h1
    have h3 := floor_of_mem hM hk
    rw [Finset.mem_Ico, h3]
    constructor
    · exact Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hM.le)
    · rw [Int.floor_lt]
      have h4 := Int.lt_floor_add_one ((c i - R) / M)
      have h5 := Nat.le_ceil (2 * R / M)
      have h6 : x i / M ≤ (c i - R) / M + 2 * R / M := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hM.le
      push_cast
      linarith
  have hsub : {z : Site | (gsq M z ∩ Metric.closedBall c R).Nonempty} ⊆
      ((Finset.Ico (⌊(c 0 - R) / M⌋) (⌊(c 0 - R) / M⌋ + (⌈2 * R / M⌉₊ + 2 : ℕ)) ×ˢ
        Finset.Ico (⌊(c 1 - R) / M⌋) (⌊(c 1 - R) / M⌋ + (⌈2 * R / M⌉₊ + 2 : ℕ)) : Finset Site) : Set Site) := by
    rintro z ⟨x, hx, hxc⟩
    have h1 := mem_closedBall_iff_norm.mp hxc
    obtain ⟨h2, h3⟩ := mem_gsq.mp hx
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨key 0 x _ h1 h2, key 1 x _ h1 h3⟩)
  refine ⟨(Finset.finite_toSet _).subset hsub, (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans (le_of_eq ?_)⟩
  rw [Set.ncard_coe_finset, Finset.card_product, Int.card_Ico, Int.card_Ico, add_sub_cancel_left, add_sub_cancel_left,
    Int.toNat_natCast, pow_two]

/-- The squares in `bset D M` near the points of a finite set. -/
lemma bsq_le {ι : Type*} {M : ℝ} (hM : 0 < M) {D : Set Plane} (J : Finset ι) (c : ι → Plane) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ z ∈ bset D M, ∃ i ∈ J, (gsq M z ∩ Metric.closedBall (c i) R).Nonempty) :
    bsq D M ≤ J.card * (⌈2 * R / M⌉₊ + 2) ^ 2 := by
  classical
  have h1 : bset D M ⊆ ⋃ i ∈ J, {z : Site | (gsq M z ∩ Metric.closedBall (c i) R).Nonempty} := fun z hz => by
    obtain ⟨i, hi, h2⟩ := h z hz
    exact mem_iUnion₂.mpr ⟨i, hi, h2⟩
  have hf : (⋃ i ∈ J, {z : Site | (gsq M z ∩ Metric.closedBall (c i) R).Nonempty}).Finite :=
    J.finite_toSet.biUnion fun i _ => (ncard_gsq_ball hM (c i) R hR).1
  refine (Set.ncard_le_ncard h1 hf).trans ?_
  have h2 : ∀ K : Finset ι, (⋃ i ∈ K, {z : Site | (gsq M z ∩ Metric.closedBall (c i) R).Nonempty}).ncard ≤
      ∑ i ∈ K, {z : Site | (gsq M z ∩ Metric.closedBall (c i) R).Nonempty}.ncard := fun K => by
    induction K using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
  refine (h2 J).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (ncard_gsq_ball hM (c i) R hR).2).trans ?_)
  rw [smul_eq_mul]

section
variable {ℓ : ℝ} (hℓ : 0 < ℓ) (S : Finset Site)

lemma mem_voronoiUnion {x : Plane} : x ∈ voronoiUnion ℓ S ↔ ∃ p ∈ S, x ∈ voronoi ℓ p := by
  unfold voronoiUnion; simp

lemma isClosed_voronoi (p : Site) : IsClosed (voronoi ℓ p) := by
  have : voronoi ℓ p = ⋂ q, {z : Plane | ‖z - triPoint ℓ p‖ ≤ ‖z - triPoint ℓ q‖} := by ext z; simp [voronoi]
  rw [this]
  exact isClosed_iInter fun q => isClosed_le (by fun_prop) (by fun_prop)

lemma isClosed_voronoiUnion : IsClosed (voronoiUnion ℓ S) :=
  S.finite_toSet.isClosed_biUnion fun p _ => isClosed_voronoi p

include hℓ

lemma voronoi_dist {p : Site} {x : Plane} (h : x ∈ voronoi ℓ p) : ‖x - triPoint ℓ p‖ ≤ ℓ := by
  obtain ⟨q, hq⟩ := exists_near hℓ x
  exact (h q).trans (hq.trans (by linarith))

lemma voronoiUnion_bounded : Bornology.IsBounded (voronoiUnion ℓ S) := by
  unfold voronoiUnion
  refine (Bornology.isBounded_biUnion S.finite_toSet).mpr fun p _ => ?_
  exact Metric.isBounded_closedBall.subset (t := Metric.closedBall (triPoint ℓ p) ℓ) fun x hx =>
    mem_closedBall_iff_norm.mpr (voronoi_dist hℓ hx)

lemma site_voronoi {p q : Site} (h : triPoint ℓ p ∈ voronoi ℓ q) : p = q := by
  have h1 := h p
  rw [sub_self, norm_zero] at h1
  exact triPoint_injective hℓ (sub_eq_zero.mp (norm_le_zero_iff.mp h1))

lemma site_voronoiUnion {p : Site} (h : triPoint ℓ p ∈ voronoiUnion ℓ S) : p ∈ S := by
  obtain ⟨q, hq, h1⟩ := (mem_voronoiUnion S).mp h
  exact site_voronoi hℓ h1 ▸ hq

lemma volume_voronoiUnion : volume (voronoiUnion ℓ S) ≤
    ENNReal.ofReal (S.card * (volume (Metric.closedBall (0 : Plane) ℓ)).toReal) := by
  have h1 : ∀ p ∈ S, volume (voronoi ℓ p) ≤ volume (Metric.closedBall (0 : Plane) ℓ) := fun p _ => by
    rw [← Measure.addHaar_closedBall_center volume (triPoint ℓ p) ℓ]
    exact measure_mono fun x hx => mem_closedBall_iff_norm.mpr (voronoi_dist hℓ hx)
  unfold voronoiUnion
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h1).trans ?_)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne,
    nsmul_eq_mul]

/-- Balls contain finitely many sites. -/
lemma finite_sites_ball (y : Plane) (r : ℝ) (hr : 0 ≤ r) : {p : Site | ‖y - triPoint ℓ p‖ ≤ r}.Finite := by
  have h1 := (summable_dcy hℓ (show (2 : ℝ) < 3 by norm_num) y).tendsto_cofinite_zero.eventually
    (gt_mem_nhds (show 0 < (1 + r) ^ (-3 : ℝ) by positivity))
  refine (Filter.eventually_cofinite.mp h1).subset fun p hp => ?_
  rw [Set.mem_ofPred_eq, not_lt]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [mem_ofPred_eq ▸ hp]) (by norm_num)

/-- **The grid squares at the boundary of a union of Voronoi cells.** -/
lemma bsq_voronoi {M : ℝ} (hM : 0 < M) : bsq (voronoiUnion ℓ S) M ≤
    (bdr ℓ (2 * ℓ + 3 / 2 * M) S).card * (⌈2 * ℓ / M⌉₊ + 2) ^ 2 := by
  classical
  refine bsq_le hM _ (triPoint ℓ) hℓ.le fun z hz => ?_
  obtain ⟨⟨x, hx, hxS⟩, h2⟩ := hz
  obtain ⟨y, hy, hyS⟩ := Set.not_subset.mp h2
  obtain ⟨s, hs, h3⟩ := (mem_voronoiUnion S).mp hxS
  have h4 := voronoi_dist hℓ h3
  obtain ⟨p, hp⟩ : ∃ p, y ∈ voronoi ℓ p := by
    have h5 := (Set.Finite.subset (s := {p : Site | ‖y - triPoint ℓ p‖ ≤ ℓ}) ?_ (Subset.refl _))
    · obtain ⟨q, hq⟩ := exists_near hℓ y
      have hne : h5.toFinset.Nonempty := ⟨q, h5.mem_toFinset.mpr (hq.trans (by linarith))⟩
      obtain ⟨p, hp, hmin⟩ := h5.toFinset.exists_min_image (fun p => ‖y - triPoint ℓ p‖) hne
      refine ⟨p, fun r => ?_⟩
      by_cases hr : ‖y - triPoint ℓ r‖ ≤ ℓ
      · exact hmin r (h5.mem_toFinset.mpr hr)
      · exact (h5.mem_toFinset.mp hp).trans (not_le.mp hr).le
    · exact finite_sites_ball hℓ y ℓ hℓ.le
  have hpS : p ∉ S := fun h => hyS ((mem_voronoiUnion S).mpr ⟨p, h, hp⟩)
  refine ⟨s, Finset.mem_filter.mpr ⟨hs, p, hpS, ?_⟩, x, hx, mem_closedBall_iff_norm.mpr h4⟩
  have h5 := voronoi_dist hℓ hp
  have h6 := gsq_diam hM hx hy
  have e : triPoint ℓ s - triPoint ℓ p = -(x - triPoint ℓ s) + (x - y) + (y - triPoint ℓ p) := by abel
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [norm_neg]
  linarith

end

end LJ.Low