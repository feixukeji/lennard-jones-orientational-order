import LJLow.CrGood

/-! # Counting sites outside uncut patches with an excess and a boundary term -/

open Set Filter Topology
namespace LJ.Low
open LJ LowStatement

variable {m n ℓ τ c c₀ : ℝ} {R N : ℕ} {S : Finset Site} {x : Mob N}

def ClearPatch (ℓ τ : ℝ) (R : ℕ) (S : Finset Site) (x : Mob N) (i : Fin N) : Prop :=
  FullPatch ℓ τ R S x i ∧ ∀ p ∉ S, 4 * ℓ ≤ ‖x i - triPoint ℓ p‖

open Classical in
noncomputable def offPatch (ℓ τ : ℝ) (R : ℕ) (S : Finset Site) (x : Mob N) :=
  Finset.univ.filter fun i => ¬ClearPatch ℓ τ R S x i

lemma mem_offPatch {i : Fin N} : i ∈ offPatch ℓ τ R S x ↔ ¬ClearPatch ℓ τ R S x i := by
  simp [offPatch]

open Classical in
noncomputable def offHex (ℓ : ℝ) (S : Finset Site) (x : Mob N) :=
  Finset.univ.filter fun i => ¬ HexS ℓ (1 / 50) (frozenConf ℓ S x) (x i)

lemma mem_offHex {i : Fin N} : i ∈ offHex ℓ S x ↔ ¬ HexS ℓ (1 / 50) (frozenConf ℓ S x) (x i) := by
  simp [offHex]

lemma mobile_inj (hi : Function.Injective (atTag (S := S) ℓ x)) : Function.Injective x :=
  fun i j h => Sum.inl.inj (hi (a₁ := .inl i) (a₂ := .inl j) h)

lemma offHex_bound {P : SPair m n ℓ} {U : Mob N → ℝ}
    (H : (frzSys ℓ S N).Hyp P c₀ c (voronoiUnion ℓ S) U) (hc₀ : 0 < c₀)
    (hx : x ∈ confs (voronoiUnion ℓ S) N) (hi : Function.Injective (atTag (S := S) ℓ x)) :
    ((offHex ℓ S x).card : ℝ) ≤ c₀⁻¹ * (U x - c) := by
  rw [inv_mul_eq_div, le_div_iff₀ hc₀, mul_comm]
  refine H.k2 _ hx (Sys.inj_unique hi) _ fun i h => ?_
  have he : range ((frzSys ℓ S N).pt x) = frozenConf ℓ S x := by
    rw [Sys.range_unique, ← tag_range]; rfl
  rw [he]
  exact mem_offHex.mp h

def Separated (s : ℝ) (x : Mob N) (A : Finset (Fin N)) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → s ≤ ‖x i - x j‖

lemma offPatch_count (P : SPair m n ℓ) (hl : 0 < ℓ) (ht : 0 < τ) (R : ℕ) (hc₀ : 0 < c₀) :
    ∃ r C : ℝ, 0 ≤ C ∧ ∀ (S : Finset Site) (N : ℕ) (c : ℝ) (U : Mob N → ℝ),
      (frzSys ℓ S N).Hyp P c₀ c (voronoiUnion ℓ S) U →
      ∀ x ∈ confs (voronoiUnion ℓ S) N, Function.Injective (atTag (S := S) ℓ x) →
        ((offPatch ℓ τ R S x).card : ℝ) ≤ C * ((U x - c) + (boundary ℓ r S).card) := by
  classical
  obtain ⟨r,e,hr,he,hgood⟩ := fit_full P hl ht R
  obtain ⟨K,hK⟩ := sep_ball (show 0 < 9/10 * ℓ by positivity) r
  obtain ⟨L,hL⟩ := frz_bdry hl r
  let C := c₀⁻¹ + K * (c₀⁻¹ + 2 / e)
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨2*ℓ+r, C+L, by positivity, ?_⟩
  intro S N c U H x hx hi
  have hi' : (frzSys ℓ S N).Inj x := Sys.inj_unique hi
  have hδ := H.k0 x hx hi'
  let D := offHex ℓ S x
  let J := (Finset.univ : Finset (Fin N × Fin N)).filter fun p => p.1 ≠ p.2 ∧ e < P.w (x p.1 - x p.2)
  have hD : (D.card : ℝ) ≤ c₀⁻¹ * (U x - c) := offHex_bound H hc₀ hx hi
  have hJ : (J.card : ℝ) ≤ 2/e * (U x - c) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ he, ← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum J _ e (fun p hp => (Finset.mem_filter.mp hp).2.2.le)).trans
      (H.k1 x hx hi' J fun _ hp => (Finset.mem_filter.mp hp).2.1)
  let T := offPatch ℓ τ R S x \ D
  let A := T.filter (fun i => ¬ Metric.closedBall (x i) r ⊆ voronoiUnion ℓ S)
  let Y := D ∪ J.image Prod.fst
  have hT : Separated (9/10 * ℓ) x T := by
    intro i hii j hj hne
    have h1 : HexS ℓ (1/50) (frozenConf ℓ S x) (x i) :=
      not_not.mp (mt mem_offHex.mpr (Finset.mem_sdiff.mp hii).2)
    rw [norm_sub_rev]
    exact (h1.sep hl (Or.inl ⟨j,rfl⟩) ((mobile_inj hi).ne (Ne.symm hne))).le
  have hA : (A.card : ℝ) ≤ L * (boundary ℓ (2*ℓ+r) S).card := by
    rw [boundary_eq, ← Finset.card_image_of_injective A (mobile_inj hi)]
    refine hL S _ ?_ ?_
    · intro z hz
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨hx j,(Finset.mem_filter.mp hj).2⟩
    · intro z hz w hw hne
      obtain ⟨i,hii,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
      exact hT i (Finset.mem_filter.mp hii).1 j (Finset.mem_filter.mp hj).1 fun h => hne (congrArg x h)
  have bad : ∀ i ∈ T \ A, ∃ j ∈ Y, ‖x j - x i‖ ≤ r := by
    intro i hii
    obtain ⟨hit,hia⟩ := Finset.mem_sdiff.mp hii
    have hb : Metric.closedBall (x i) r ⊆ voronoiUnion ℓ S :=
      by_contra fun h => hia (Finset.mem_filter.mpr ⟨hit,h⟩)
    by_contra! h
    refine mem_offPatch.mp (Finset.mem_sdiff.mp hit).1 ⟨hgood S N x hi' i hb ?_ ?_, ?_⟩
    · intro j hj
      by_contra hhex
      exact (h j (Finset.mem_union_left _ (mem_offHex.mpr hhex))).not_ge hj
    · intro j k hjk hj _
      by_contra! hw
      have h1 : (j,k) ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk, hw⟩
      exact (h j (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.fst h1))).not_ge hj
    · intro p hp
      by_contra! h0
      have h1 : triPoint ℓ p ∈ Metric.closedBall (x i) r := by
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; linarith
      exact hp (site_voronoiUnion hl S (hb h1))
  choose! j hj using bad
  have hta : (T \ A).card ≤ K * Y.card := by
    refine card_fiber_le (h := j) (fun i hi => (hj i hi).1) fun p _ => ?_
    refine hK _ x (x p) ?_ ?_
    · intro a ha b hb hab
      exact hT _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1 _
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).1 hab
    · intro a ha
      obtain ⟨ha1,hap⟩ := Finset.mem_filter.mp ha
      rw [norm_sub_rev, ← hap]; exact (hj a ha1).2
  have hY : Y.card ≤ D.card + J.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have htotal : (offPatch ℓ τ R S x).card ≤ D.card + A.card + K * (D.card + J.card) := by
    have h01 := Finset.card_le_card (show offPatch ℓ τ R S x ⊆ T ∪ D by
      intro a ha; simp only [T,Finset.mem_union,Finset.mem_sdiff]; tauto)
    have h02 := Finset.card_le_card (show T ⊆ (T \ A) ∪ A by
      intro a ha; simp only [Finset.mem_union,Finset.mem_sdiff]; tauto)
    have h03 := hta.trans (Nat.mul_le_mul_left K hY)
    have h04 := Finset.card_union_le T D
    have h05 := Finset.card_union_le (T \ A) A
    omega
  have htr : ((offPatch ℓ τ R S x).card : ℝ) ≤ (D.card : ℝ) + A.card + K * ((D.card : ℝ) + J.card) :=
    by exact_mod_cast htotal
  have hs : ((offPatch ℓ τ R S x).card : ℝ) ≤ C * (U x - c) + L * (boundary ℓ (2*ℓ+r) S).card := by
    unfold C
    linarith only [htr,hA,hD,mul_le_mul_of_nonneg_left (add_le_add hD hJ) (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  linarith only [hs,mul_nonneg hc (Nat.cast_nonneg (boundary ℓ (2*ℓ+r) S).card),
    mul_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L) hδ]

end LJ.Low
