import LJLow.Count

/-!
# Solid subsets of a finite set of sites

* `cr A B`: number of bonds between `A` and `B`; `bd_add_cr`, `cr_comm`, `bd_union`;
* `scs A`: the `*`-components of a finite set `A`, with the characterization `mem_scs`;
* `rim E` (`∂*E` in the paper), `IsSol E C` (`C ∈ 𝒮(E)`), `Sol E`;
* `IsSol.glue`, `IsSol.unfill`, `IsSol.remove`: gluing solid sets, turning some holes into holes of
  the region, and removing holes from a region (Lemma 14.2).

In contrast to the paper `E` need not be connected here.
-/

namespace LJ.Low

open Finset
open SimpleGraph (Reachable Adj reachable_iff_reflTransGen)

/-! ### Bonds between two finite sets -/

/-- The number of bonds from `A` to `B`. -/
def cr (A B : Finset Site) : ℕ := ((A ×ˢ dirs).filter fun e => e.1 + e.2 ∈ B).card

lemma bd_eq_card (A : Finset Site) :
    bd (A : Set Site) = ((A ×ˢ dirs).filter fun e => e.1 + e.2 ∉ A).card := by
  rw [bd, ← Set.ncard_coe_finset]
  congr 1
  ext e
  simp only [bondsOf, Set.mem_ofPred_eq, coe_filter, mem_product, mem_dirs, mem_coe]
  tauto

lemma card_dirs : dirs.card = 4 := by decide

lemma bd_add_cr (A : Finset Site) : bd (A : Set Site) + cr A A = 4 * A.card := by
  rw [bd_eq_card, cr, add_comm, card_filter_add_card_filter_not, card_product, card_dirs, mul_comm]

lemma cr_union_left {A A' : Finset Site} (h : Disjoint A A') (B : Finset Site) :
    cr (A ∪ A') B = cr A B + cr A' B := by
  rw [cr, union_product, filter_union, card_union_of_disjoint, cr, cr]
  refine disjoint_filter_filter ?_
  rw [disjoint_left]
  rintro e he he'
  exact disjoint_left.mp h (mem_product.mp he).1 (mem_product.mp he').1

lemma cr_union_right {B B' : Finset Site} (h : Disjoint B B') (A : Finset Site) :
    cr A (B ∪ B') = cr A B + cr A B' := by
  rw [cr, cr, cr, ← card_union_of_disjoint]
  · congr 1
    ext e
    simp only [mem_filter, mem_union]
    tauto
  · rw [disjoint_left]
    rintro e he he'
    exact disjoint_left.mp h (mem_filter.mp he).2 (mem_filter.mp he').2

lemma cr_comm (A B : Finset Site) : cr A B = cr B A := by
  have key : ∀ A B : Finset Site, cr A B ≤ cr B A := by
    intro A B
    refine card_le_card_of_injOn flip ?_ (flip_injective.injOn)
    rintro ⟨x, d⟩ h
    simp only [coe_filter, mem_product, mem_dirs, Set.mem_ofPred_eq] at h
    simp only [flip, coe_filter, mem_product, mem_dirs, Set.mem_ofPred_eq, add_neg_cancel_right]
    exact ⟨⟨h.2, h.1.2.neg⟩, h.1.1⟩
  exact le_antisymm (key A B) (key B A)

lemma bd_union {A B : Finset Site} (h : Disjoint A B) :
    bd ((A ∪ B : Finset Site) : Set Site) + 2 * cr A B = bd (A : Set Site) + bd (B : Set Site) := by
  have h1 := bd_add_cr (A ∪ B)
  have h2 := bd_add_cr A
  have h3 := bd_add_cr B
  rw [cr_union_left h, cr_union_right h, cr_union_right h, card_union_of_disjoint h,
    cr_comm B A] at h1
  omega

lemma cr_eq_zero {A B : Finset Site} (h : ∀ x ∈ A, ∀ y ∈ B, ¬ Nbr x y) : cr A B = 0 := by
  rw [cr, card_eq_zero, filter_eq_empty_iff]
  intro e he he'
  exact h _ (mem_product.mp he).1 _ he' ((mem_dirs.mp (mem_product.mp he).2).nbr _)

/-! ### The `*`-components of a finite set -/

open Classical in
/-- The `*`-component of `x` in the finite set `A`. -/
noncomputable def scp (A : Finset Site) (x : Site) : Finset Site :=
  A.filter (· ∈ scomp (A : Set Site) x)

lemma coe_scp (A : Finset Site) (x : Site) : (scp A x : Set Site) = scomp (A : Set Site) x := by
  ext y
  simp only [scp, coe_filter, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- The `*`-components of a finite set. -/
noncomputable def scs (A : Finset Site) : Finset (Finset Site) := A.image (scp A)

lemma star_closed_reachable {A H : Set Site} (hc : ∀ x ∈ H, ∀ y ∈ A, Star x y → y ∈ H)
    {x y : Site} (hx : x ∈ H) (h : (sgr A).Reachable x y) : y ∈ H := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hx
  | tail _ h ih => exact hc _ ih _ h.2.1 h.2.2

lemma mem_scs {A H : Finset Site} : H ∈ scs A ↔ H.Nonempty ∧ H ⊆ A ∧ SConn (H : Set Site) ∧
    ∀ x ∈ H, ∀ y ∈ A, Star x y → y ∈ H := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    have h1 := coe_scp A x
    refine ⟨⟨x, ?_⟩, ?_, ?_, ?_⟩
    · rw [← mem_coe, h1]
      exact self_mem_compOf (mem_coe.mpr hx)
    · rw [← coe_subset, h1]
      exact compOf_subset
    · rw [h1]
      exact scomp_sconn _ _
    · intro u hu v hv huv
      rw [← mem_coe, h1] at hu ⊢
      exact compOf_adj hu (mem_coe.mpr hv) huv
  · rintro ⟨⟨x, hx⟩, h1, h2, h3⟩
    refine mem_image.mpr ⟨x, h1 hx, ?_⟩
    rw [← coe_inj, coe_scp]
    ext y
    constructor
    · intro h
      exact star_closed_reachable (A := (A : Set Site)) (H := (H : Set Site)) h3 hx h.2
    · intro h
      exact ⟨h1 h, (h2 x hx y h).mono (sgr_mono (coe_subset.mpr h1))⟩

lemma scs_nonempty {A H : Finset Site} (h : H ∈ scs A) : H.Nonempty := (mem_scs.mp h).1

lemma scs_subset {A H : Finset Site} (h : H ∈ scs A) : H ⊆ A := (mem_scs.mp h).2.1

lemma scs_eq_of_mem {A H H' : Finset Site} (h : H ∈ scs A) (h' : H' ∈ scs A) {x : Site}
    (hx : x ∈ H) (hx' : x ∈ H') : H = H' := by
  have key : ∀ {H H' : Finset Site}, H ∈ scs A → H' ∈ scs A → x ∈ H → x ∈ H' → H ⊆ H' := by
    intro H H' h h' hx hx' y hy
    obtain ⟨_, h1, h2, _⟩ := mem_scs.mp h
    obtain ⟨_, _, _, h3⟩ := mem_scs.mp h'
    exact star_closed_reachable (A := (A : Set Site)) (H := (H' : Set Site)) h3 hx'
      ((h2 x hx y hy).mono (sgr_mono (coe_subset.mpr h1)))
  exact Subset.antisymm (key h h' hx hx') (key h' h hx' hx)

lemma scs_disjoint {A H H' : Finset Site} (h : H ∈ scs A) (h' : H' ∈ scs A) (hne : H ≠ H') :
    Disjoint H H' :=
  disjoint_left.mpr fun _ hx hx' => hne (scs_eq_of_mem h h' hx hx')

lemma scs_not_star {A H H' : Finset Site} (h : H ∈ scs A) (h' : H' ∈ scs A) (hne : H ≠ H')
    {x y : Site} (hx : x ∈ H) (hy : y ∈ H') : ¬ Star x y := fun hxy =>
  hne (scs_eq_of_mem h h' ((mem_scs.mp h).2.2.2 x hx y (scs_subset h' hy) hxy) hy)

lemma exists_scs {A : Finset Site} {x : Site} (hx : x ∈ A) : ∃ H ∈ scs A, x ∈ H :=
  ⟨scp A x, mem_image_of_mem _ hx, by
    rw [← mem_coe, coe_scp]; exact self_mem_compOf (mem_coe.mpr hx)⟩

lemma scs_biUnion (A : Finset Site) : (scs A).biUnion id = A := by
  ext x
  simp only [mem_biUnion, id]
  exact ⟨fun ⟨H, h, hx⟩ => scs_subset h hx, exists_scs⟩

lemma scs_pairwiseDisjoint (A : Finset Site) :
    ((scs A : Finset (Finset Site)) : Set (Finset Site)).PairwiseDisjoint id :=
  fun _ h _ h' hne => scs_disjoint h h' hne

/-- A family of `*`-connected sets which are pairwise not `*`-adjacent consists of the
`*`-components of its union. -/
lemma scs_of_family {Y : Finset (Finset Site)} (h1 : ∀ H ∈ Y, H.Nonempty)
    (h2 : ∀ H ∈ Y, SConn (H : Set Site))
    (h3 : ∀ H ∈ Y, ∀ H' ∈ Y, H ≠ H' → Disjoint H H' ∧ ∀ x ∈ H, ∀ y ∈ H', ¬ Star x y) :
    scs (Y.biUnion id) = Y := by
  have h4 : Y ⊆ scs (Y.biUnion id) := by
    intro H hH
    refine mem_scs.mpr ⟨h1 H hH, subset_biUnion_of_mem id hH, h2 H hH, ?_⟩
    intro x hx y hy hxy
    obtain ⟨H', hH', hy'⟩ := mem_biUnion.mp hy
    by_cases hne : H = H'
    · exact hne ▸ hy'
    · exact absurd hxy ((h3 H hH H' hH' hne).2 x hx y hy')
  refine Subset.antisymm (fun H hH => ?_) h4
  obtain ⟨x, hx⟩ := scs_nonempty hH
  obtain ⟨H', hH', hx'⟩ := mem_biUnion.mp (scs_subset hH hx)
  rw [scs_eq_of_mem hH (h4 hH') hx hx']
  exact hH'

lemma scs_union {A B : Finset Site} (hd : Disjoint A B) (hs : ∀ x ∈ A, ∀ y ∈ B, ¬ Star x y) :
    scs (A ∪ B) = scs A ∪ scs B ∧ Disjoint (scs A) (scs B) := by
  have hdis : Disjoint (scs A) (scs B) := by
    rw [disjoint_left]
    intro H h h'
    obtain ⟨x, hx⟩ := scs_nonempty h
    exact disjoint_left.mp hd (scs_subset h hx) (scs_subset h' hx)
  refine ⟨?_, hdis⟩
  have h1 : (scs A ∪ scs B).biUnion id = A ∪ B := by
    rw [union_biUnion, scs_biUnion, scs_biUnion]
  rw [← h1]
  refine scs_of_family ?_ ?_ ?_
  · intro H hH
    rcases mem_union.mp hH with h | h <;> exact scs_nonempty h
  · intro H hH
    rcases mem_union.mp hH with h | h <;> exact (mem_scs.mp h).2.2.1
  · intro H hH H' hH' hne
    rcases mem_union.mp hH with h | h <;> rcases mem_union.mp hH' with h' | h'
    · exact ⟨scs_disjoint h h' hne, fun x hx y hy => scs_not_star h h' hne hx hy⟩
    · exact ⟨disjoint_of_subset_left (scs_subset h) (disjoint_of_subset_right (scs_subset h') hd),
        fun x hx y hy => hs x (scs_subset h hx) y (scs_subset h' hy)⟩
    · exact ⟨(disjoint_of_subset_left (scs_subset h') (disjoint_of_subset_right (scs_subset h)
        hd)).symm, fun x hx y hy hxy => hs y (scs_subset h' hy) x (scs_subset h hx) hxy.symm⟩
    · exact ⟨scs_disjoint h h' hne, fun x hx y hy => scs_not_star h h' hne hx hy⟩

/-- Removing some of the `*`-components. -/
lemma scs_sdiff {A : Finset Site} {Y : Finset (Finset Site)} (hY : Y ⊆ scs A) :
    scs (A \ Y.biUnion id) = scs A \ Y ∧ scs (Y.biUnion id) = Y := by
  have h1 : (scs A \ Y).biUnion id = A \ Y.biUnion id := by
    ext x
    simp only [mem_biUnion, mem_sdiff, id]
    constructor
    · rintro ⟨H, ⟨hH, hHY⟩, hx⟩
      refine ⟨scs_subset hH hx, ?_⟩
      rintro ⟨H', hH', hx'⟩
      exact hHY (scs_eq_of_mem hH (hY hH') hx hx' ▸ hH')
    · rintro ⟨hx, hn⟩
      obtain ⟨H, hH, hxH⟩ := exists_scs hx
      exact ⟨H, ⟨hH, fun h => hn ⟨H, h, hxH⟩⟩, hxH⟩
  rw [← h1]
  constructor <;> refine scs_of_family ?_ ?_ ?_
  · exact fun H hH => scs_nonempty (mem_sdiff.mp hH).1
  · exact fun H hH => (mem_scs.mp (mem_sdiff.mp hH).1).2.2.1
  · exact fun H hH H' hH' hne => ⟨scs_disjoint (mem_sdiff.mp hH).1 (mem_sdiff.mp hH').1 hne,
      fun x hx y hy => scs_not_star (mem_sdiff.mp hH).1 (mem_sdiff.mp hH').1 hne hx hy⟩
  · exact fun H hH => scs_nonempty (hY hH)
  · exact fun H hH => (mem_scs.mp (hY hH)).2.2.1
  · exact fun H hH H' hH' hne => ⟨scs_disjoint (hY hH) (hY hH') hne,
      fun x hx y hy => scs_not_star (hY hH) (hY hH') hne hx hy⟩

lemma sum_card_scs (A : Finset Site) : ∑ H ∈ scs A, H.card = A.card := by
  conv_rhs => rw [← scs_biUnion A]
  exact (card_biUnion fun H h H' h' hne => scs_disjoint h h' hne).symm

/-- `b` is additive over families of pairwise non-adjacent sets. -/
lemma bd_family {Y : Finset (Finset Site)}
    (h : ∀ H ∈ Y, ∀ H' ∈ Y, H ≠ H' → Disjoint H H' ∧ ∀ x ∈ H, ∀ y ∈ H', ¬ Star x y) :
    bd ((Y.biUnion id : Finset Site) : Set Site) = ∑ H ∈ Y, bd (H : Set Site) := by
  induction Y using Finset.induction_on with
  | empty => simp [bd, bondsOf]
  | @insert H Y hH ih =>
    have h1 := ih fun K hK K' hK' => h K (mem_insert_of_mem hK) K' (mem_insert_of_mem hK')
    have h2 : ∀ K ∈ Y, Disjoint H K ∧ ∀ x ∈ H, ∀ y ∈ K, ¬ Star x y := fun K hK =>
      h H (mem_insert_self _ _) K (mem_insert_of_mem hK) fun he => hH (he ▸ hK)
    have h3 : Disjoint H (Y.biUnion id) := (disjoint_biUnion_right _ _ _).mpr fun K hK => (h2 K hK).1
    have h4 : cr H (Y.biUnion id) = 0 := cr_eq_zero fun x hx y hy hxy => by
      obtain ⟨K, hK, hy'⟩ := mem_biUnion.mp hy
      exact (h2 K hK).2 x hx y hy' hxy.star
    have h5 := bd_union h3
    rw [h4] at h5
    rw [biUnion_insert, sum_insert hH, ← h1]
    simpa using h5

lemma sum_bd_scs (A : Finset Site) : ∑ H ∈ scs A, bd (H : Set Site) = bd (A : Set Site) := by
  conv_rhs => rw [← scs_biUnion A]
  exact (bd_family fun H h H' h' hne =>
    ⟨scs_disjoint h h' hne, fun x hx y hy => scs_not_star h h' hne hx hy⟩).symm

/-! ### Solid sets -/

/-- `∂*E`: the sites of `E` which are `*`-adjacent to the complement. -/
noncomputable def rim (E : Finset Site) : Finset Site :=
  @Finset.filter _ (fun x => ∃ y, y ∉ E ∧ Star x y) (Classical.decPred _) E

lemma mem_rim {E : Finset Site} {x : Site} : x ∈ rim E ↔ x ∈ E ∧ ∃ y, y ∉ E ∧ Star x y := by
  rw [rim]; exact @mem_filter _ _ (Classical.decPred _) _ _

lemma coe_rim (E : Finset Site) : (rim E : Set Site) = outer (E : Set Site) := by
  ext x; rw [mem_coe, mem_rim]; rfl

lemma mem_of_not_rim {E : Finset Site} {x y : Site} (hx : x ∈ E) (h : x ∉ rim E) (hxy : Star x y) :
    y ∈ E := by
  by_contra hy
  exact h (mem_rim.mpr ⟨hx, y, hy, hxy⟩)

/-- `C ∈ 𝒮(E)`. -/
structure IsSol (E C : Finset Site) : Prop where
  sub : C ⊆ E
  rim : rim E ⊆ C
  conn : ∀ x ∈ C, ∀ y ∈ C, (gr (E : Set Site)).Reachable x y → (gr (C : Set Site)).Reachable x y

/-- The set `𝒮(E)`. -/
noncomputable def Sol (E : Finset Site) : Finset (Finset Site) :=
  @Finset.filter _ (IsSol E) (Classical.decPred _) E.powerset

lemma mem_Sol {E C : Finset Site} : C ∈ Sol E ↔ IsSol E C := by
  rw [Sol]
  refine (@mem_filter _ _ (Classical.decPred _) _ _).trans ?_
  rw [mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.sub, h⟩⟩

lemma isSol_self (E : Finset Site) : IsSol E E :=
  ⟨Subset.refl _, fun _ h => (mem_rim.mp h).1, fun _ _ _ _ h => h⟩

lemma IsSol.star_mem {E C : Finset Site} (h : IsSol E C) {x y : Site} (hx : x ∈ E \ C)
    (hxy : Star x y) : y ∈ E :=
  mem_of_not_rim (mem_sdiff.mp hx).1 (fun hr => (mem_sdiff.mp hx).2 (h.rim hr)) hxy

lemma IsSol.trans {E E' C : Finset Site} (h : IsSol E E') (h' : IsSol E' C) : IsSol E C := by
  refine ⟨h'.sub.trans h.sub, fun x hx => h'.rim ?_, fun x hx y hy hxy =>
    h'.conn x hx y hy (h.conn x (h'.sub hx) y (h'.sub hy) hxy)⟩
  obtain ⟨_, y, hy, hxy⟩ := mem_rim.mp hx
  exact mem_rim.mpr ⟨h.rim hx, y, fun hn => hy (h.sub hn), hxy⟩

/-- A site of `E` which can be reached from a solid set `C` in `E`, is adjacent to `C` or in it, or in
a hole. Here: every site of `E` which is joined to a site of `C` in `E`. -/
lemma IsSol.pconn {E C : Finset Site} (h : IsSol E C) (hE : PConn (E : Set Site)) :
    PConn (C : Set Site) := fun x hx y hy =>
  h.conn x hx y hy (hE x (h.sub hx) y (h.sub hy))

/-- `b(C) = b(E) + ∑ b(H)`. -/
lemma IsSol.bd_eq {E C : Finset Site} (h : IsSol E C) :
    bd (C : Set Site) = bd (E : Set Site) + ∑ H ∈ scs (E \ C), bd (H : Set Site) := by
  rw [sum_bd_scs]
  have hd : Disjoint C (E \ C) := disjoint_sdiff
  have h1 := bd_union hd
  rw [union_sdiff_of_subset h.sub] at h1
  have h2 := bd_add_cr (E \ C)
  have h3 : cr (E \ C) (C ∪ E \ C) = 4 * (E \ C).card := by
    rw [cr, filter_true_of_mem, card_product, card_dirs, mul_comm]
    intro e he
    rw [union_sdiff_of_subset h.sub]
    exact h.star_mem (mem_product.mp he).1 ((mem_dirs.mp (mem_product.mp he).2).nbr _).star
  rw [cr_union_right hd, cr_comm _ C] at h3
  omega

lemma IsSol.card_eq {E C : Finset Site} (h : IsSol E C) :
    E.card = C.card + ∑ H ∈ scs (E \ C), H.card := by
  rw [sum_card_scs, card_sdiff_of_subset h.sub]
  have := card_le_card h.sub
  omega

/-- Gluing solid sets in disjoint regions. -/
lemma IsSol.glue {E₁ E₂ C₁ C₂ : Finset Site} (hd : Disjoint E₁ E₂) (h₁ : IsSol E₁ C₁)
    (h₂ : IsSol E₂ C₂) : IsSol (E₁ ∪ E₂) (C₁ ∪ C₂) ∧
      scs ((E₁ ∪ E₂) \ (C₁ ∪ C₂)) = scs (E₁ \ C₁) ∪ scs (E₂ \ C₂) ∧
      Disjoint (scs (E₁ \ C₁)) (scs (E₂ \ C₂)) := by
  refine ⟨⟨union_subset_union h₁.sub h₂.sub, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨hx1, y, hy, hxy⟩ := mem_rim.mp hx
    rw [mem_union, not_or] at hy
    rcases mem_union.mp hx1 with h | h
    · exact mem_union_left _ (h₁.rim (mem_rim.mpr ⟨h, y, hy.1, hxy⟩))
    · exact mem_union_right _ (h₂.rim (mem_rim.mpr ⟨h, y, hy.2, hxy⟩))
  · -- follow a path in the union
    have hle1 : gr (C₁ : Set Site) ≤ gr ((C₁ ∪ C₂ : Finset Site) : Set Site) :=
      gr_mono (coe_subset.mpr subset_union_left)
    have hle2 : gr (C₂ : Set Site) ≤ gr ((C₁ ∪ C₂ : Finset Site) : Set Site) :=
      gr_mono (coe_subset.mpr subset_union_right)
    -- the state after each step
    have key : ∀ x ∈ C₁ ∪ C₂, ∀ z, (gr ((E₁ ∪ E₂ : Finset Site) : Set Site)).Reachable x z →
        (∃ c ∈ C₁, (gr ((C₁ ∪ C₂ : Finset Site) : Set Site)).Reachable x c ∧
          (gr (E₁ : Set Site)).Reachable c z) ∨
        (∃ c ∈ C₂, (gr ((C₁ ∪ C₂ : Finset Site) : Set Site)).Reachable x c ∧
          (gr (E₂ : Set Site)).Reachable c z) := by
      intro x hx z hz
      rw [reachable_iff_reflTransGen] at hz
      induction hz with
      | refl =>
        rcases mem_union.mp hx with h | h
        · exact Or.inl ⟨x, h, Reachable.refl _, Reachable.refl _⟩
        · exact Or.inr ⟨x, h, Reachable.refl _, Reachable.refl _⟩
      | @tail u v _ huv ih =>
        have hu : u ∈ E₁ ∪ E₂ := huv.1
        have hv : v ∈ E₁ ∪ E₂ := huv.2.1
        -- membership of the end point in the region of the state
        have hin : ∀ {E C : Finset Site} {c u : Site}, C ⊆ E → c ∈ C →
            (gr (E : Set Site)).Reachable c u → u ∈ E := by
          intro E C c u hC hc hr
          rw [reachable_iff_reflTransGen] at hr
          cases hr with
          | refl => exact hC hc
          | tail _ h => exact h.2.1
        rcases ih with ⟨c, hc, h1, h2⟩ | ⟨c, hc, h1, h2⟩
        · have huE := hin h₁.sub hc h2
          by_cases hvE : v ∈ E₁
          · exact Or.inl ⟨c, hc, h1, h2.trans (Adj.reachable (G := gr (E₁ : Set Site))
              ⟨huE, hvE, huv.2.2⟩)⟩
          · have hvE2 : v ∈ E₂ := (mem_union.mp hv).resolve_left hvE
            have huC : u ∈ C₁ := h₁.rim (mem_rim.mpr ⟨huE, v, hvE, huv.2.2.star⟩)
            have hvC : v ∈ C₂ := h₂.rim (mem_rim.mpr ⟨hvE2, u, fun h =>
              disjoint_left.mp hd huE h, huv.2.2.symm.star⟩)
            refine Or.inr ⟨v, hvC, (h1.trans ((h₁.conn c hc u huC h2).mono hle1)).trans ?_,
              Reachable.refl _⟩
            exact Adj.reachable (G := gr ((C₁ ∪ C₂ : Finset Site) : Set Site))
              ⟨mem_union_left _ huC, mem_union_right _ hvC, huv.2.2⟩
        · have huE := hin h₂.sub hc h2
          by_cases hvE : v ∈ E₂
          · exact Or.inr ⟨c, hc, h1, h2.trans (Adj.reachable (G := gr (E₂ : Set Site))
              ⟨huE, hvE, huv.2.2⟩)⟩
          · have hvE2 : v ∈ E₁ := (mem_union.mp hv).resolve_right hvE
            have huC : u ∈ C₂ := h₂.rim (mem_rim.mpr ⟨huE, v, hvE, huv.2.2.star⟩)
            have hvC : v ∈ C₁ := h₁.rim (mem_rim.mpr ⟨hvE2, u, fun h =>
              disjoint_left.mp hd h huE, huv.2.2.symm.star⟩)
            refine Or.inl ⟨v, hvC, (h1.trans ((h₂.conn c hc u huC h2).mono hle2)).trans ?_,
              Reachable.refl _⟩
            exact Adj.reachable (G := gr ((C₁ ∪ C₂ : Finset Site) : Set Site))
              ⟨mem_union_right _ huC, mem_union_left _ hvC, huv.2.2⟩
    intro x hx y hy hxy
    have hE : ∀ {c z : Site} {E C : Finset Site}, C ⊆ E → c ∈ C →
        (gr (E : Set Site)).Reachable c z → z ∈ E := by
      intro c z E C hC hc hr
      rw [reachable_iff_reflTransGen] at hr
      cases hr with
      | refl => exact hC hc
      | tail _ h => exact h.2.1
    rcases key x hx y hxy with ⟨c, hc, h1, h2⟩ | ⟨c, hc, h1, h2⟩
    · have hyE := hE h₁.sub hc h2
      have hyC : y ∈ C₁ := (mem_union.mp hy).resolve_right fun h =>
        disjoint_left.mp hd hyE (h₂.sub h)
      exact h1.trans ((h₁.conn c hc y hyC h2).mono hle1)
    · have hyE := hE h₂.sub hc h2
      have hyC : y ∈ C₂ := (mem_union.mp hy).resolve_left fun h =>
        disjoint_left.mp hd (h₁.sub h) hyE
      exact h1.trans ((h₂.conn c hc y hyC h2).mono hle2)
  · have h1 : (E₁ ∪ E₂) \ (C₁ ∪ C₂) = (E₁ \ C₁) ∪ (E₂ \ C₂) := by
      ext x
      simp only [mem_sdiff, mem_union, not_or]
      constructor
      · rintro ⟨h | h, h3, h4⟩
        exacts [Or.inl ⟨h, h3⟩, Or.inr ⟨h, h4⟩]
      · rintro (⟨h, h3⟩ | ⟨h, h3⟩)
        · exact ⟨Or.inl h, h3, fun h4 => disjoint_left.mp hd h (h₂.sub h4)⟩
        · exact ⟨Or.inr h, fun h4 => disjoint_left.mp hd (h₁.sub h4) h, h3⟩
    rw [h1]
    refine scs_union (disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset hd))
      fun x hx y hy hxy => ?_
    exact disjoint_left.mp hd (h₁.star_mem hx hxy) (mem_sdiff.mp hy).1

/-- Some of the holes are removed from the region. -/
lemma IsSol.unfill {E C : Finset Site} (h : IsSol E C) {Y : Finset (Finset Site)}
    (hY : Y ⊆ scs (E \ C)) : IsSol (E \ Y.biUnion id) C ∧
      scs ((E \ Y.biUnion id) \ C) = scs (E \ C) \ Y := by
  have hsub : ∀ x ∈ Y.biUnion id, x ∈ E \ C := by
    intro x hx
    obtain ⟨H, hH, hx'⟩ := mem_biUnion.mp hx
    exact scs_subset (hY hH) hx'
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    exact mem_sdiff.mpr ⟨h.sub hx, fun hx' => (mem_sdiff.mp (hsub x hx')).2 hx⟩
  · intro x hx
    obtain ⟨hx1, y, hy, hxy⟩ := mem_rim.mp hx
    obtain ⟨hxE, hxY⟩ := mem_sdiff.mp hx1
    by_contra hxC
    have hyE : y ∈ E := h.star_mem (mem_sdiff.mpr ⟨hxE, hxC⟩) hxy
    have hyY : y ∈ Y.biUnion id := by
      by_contra hn
      exact hy (mem_sdiff.mpr ⟨hyE, hn⟩)
    obtain ⟨H, hH, hy'⟩ := mem_biUnion.mp hyY
    exact hxY (mem_biUnion.mpr ⟨H, hH, (mem_scs.mp (hY hH)).2.2.2 y hy' x
      (mem_sdiff.mpr ⟨hxE, hxC⟩) hxy.symm⟩)
  · intro x hx y hy hxy
    exact h.conn x hx y hy (hxy.mono (gr_mono (coe_subset.mpr sdiff_subset)))
  · rw [← (scs_sdiff hY).1]
    congr 1
    ext x
    simp only [mem_sdiff]
    tauto

/-- Removing one hole from a region. -/
lemma isSol_sdiff {E H : Finset Site} (hH : InH H) (hsub : H ⊆ E) (hr : Disjoint H (rim E)) :
    IsSol E (E \ H) := by
  have hstar : ∀ x ∈ H, ∀ y, Star x y → y ∈ E := fun x hx y hxy =>
    mem_of_not_rim (hsub hx) (fun h => disjoint_left.mp hr hx h) hxy
  have ho : outer (H : Set Site)ᶜ ⊆ ((E \ H : Finset Site) : Set Site) := by
    rintro x ⟨hx, y, hy, hxy⟩
    have hy' : y ∈ H := by simpa using hy
    have hx' : x ∉ H := hx
    exact mem_coe.mpr (mem_sdiff.mpr ⟨hstar y hy' x hxy.symm, hx'⟩)
  have hoc : PConn (outer (H : Set Site)ᶜ) :=
    outer_connected hH.2.2 (by rw [compl_compl]; exact hH.2.1)
  refine ⟨sdiff_subset, fun x hx => mem_sdiff.mpr ⟨(mem_rim.mp hx).1,
    fun h => disjoint_left.mp hr h hx⟩, ?_⟩
  intro x hx y hy hxy
  have key : ∀ z, (gr (E : Set Site)).Reachable x z →
      (z ∉ H → (gr ((E \ H : Finset Site) : Set Site)).Reachable x z) ∧
      (z ∈ H → ∀ w ∈ outer (H : Set Site)ᶜ, (gr ((E \ H : Finset Site) : Set Site)).Reachable x w) := by
    intro z hz
    rw [reachable_iff_reflTransGen] at hz
    induction hz with
    | refl => exact ⟨fun _ => Reachable.refl _, fun h => absurd h (mem_sdiff.mp hx).2⟩
    | @tail u v _ huv ih =>
      constructor
      · intro hv
        by_cases hu : u ∈ H
        · refine ih.2 hu v ⟨hv, u, ?_, huv.2.2.symm.star⟩
          simpa using hu
        · exact (ih.1 hu).trans (Adj.reachable (G := gr ((E \ H : Finset Site) : Set Site))
            ⟨mem_coe.mpr (mem_sdiff.mpr ⟨huv.1, hu⟩), mem_coe.mpr (mem_sdiff.mpr ⟨huv.2.1, hv⟩),
              huv.2.2⟩)
      · intro hv w hw
        by_cases hu : u ∈ H
        · exact ih.2 hu w hw
        · refine (ih.1 hu).trans ((hoc u ⟨hu, v, ?_, huv.2.2.star⟩ w hw).mono (gr_mono ho))
          simpa using hv
  exact (key y hxy).1 (mem_sdiff.mp hy).2

/-- Removing a family of holes from a region (Lemma 14.2 (a), first statement). -/
lemma isSol_remove {E : Finset Site} (Y : Finset (Finset Site)) (h1 : ∀ H ∈ Y, InH H)
    (h2 : ∀ H ∈ Y, H ⊆ E) (h3 : ∀ H ∈ Y, Disjoint H (rim E))
    (h4 : ∀ H ∈ Y, ∀ H' ∈ Y, H ≠ H' → Disjoint H H' ∧ ∀ x ∈ H, ∀ y ∈ H', ¬ Star x y) :
    IsSol E (E \ Y.biUnion id) ∧ scs (E \ (E \ Y.biUnion id)) = Y := by
  constructor
  · induction Y using Finset.induction_on with
    | empty => simpa using isSol_self E
    | @insert H Y hH ih =>
      have ih' := ih (fun K hK => h1 K (mem_insert_of_mem hK)) (fun K hK => h2 K (mem_insert_of_mem hK))
        (fun K hK => h3 K (mem_insert_of_mem hK))
        fun K hK K' hK' => h4 K (mem_insert_of_mem hK) K' (mem_insert_of_mem hK')
      have h5 : ∀ K ∈ Y, Disjoint H K ∧ ∀ x ∈ H, ∀ y ∈ K, ¬ Star x y := fun K hK =>
        h4 H (mem_insert_self _ _) K (mem_insert_of_mem hK) fun he => hH (he ▸ hK)
      have e : E \ (insert H Y).biUnion id = (E \ Y.biUnion id) \ H := by
        ext x
        simp only [biUnion_insert, id, mem_sdiff, mem_union]
        tauto
      rw [e]
      refine ih'.trans (isSol_sdiff (h1 H (mem_insert_self _ _)) ?_ ?_)
      · intro x hx
        refine mem_sdiff.mpr ⟨h2 H (mem_insert_self _ _) hx, fun hx' => ?_⟩
        obtain ⟨K, hK, hxK⟩ := mem_biUnion.mp hx'
        exact disjoint_left.mp (h5 K hK).1 hx hxK
      · rw [disjoint_left]
        intro x hx hxr
        obtain ⟨hx1, y, hy, hxy⟩ := mem_rim.mp hxr
        have hyE : y ∈ E := mem_of_not_rim (h2 H (mem_insert_self _ _) hx)
          (fun h => disjoint_left.mp (h3 H (mem_insert_self _ _)) hx h) hxy
        have hyY : y ∈ Y.biUnion id := by
          by_contra hn
          exact hy (mem_sdiff.mpr ⟨hyE, hn⟩)
        obtain ⟨K, hK, hyK⟩ := mem_biUnion.mp hyY
        exact (h5 K hK).2 x hx y hyK hxy
  · have e : E \ (E \ Y.biUnion id) = Y.biUnion id := by
      rw [sdiff_sdiff_right_self]
      exact inter_eq_right.mpr (biUnion_subset.mpr h2)
    rw [e]
    exact scs_of_family (fun H hH => (h1 H hH).1) (fun H hH => (h1 H hH).2.1) h4

/-- The holes of a connected solid set belong to `ℋ`. -/
lemma IsSol.inH {E C H : Finset Site} (h : IsSol E C) (hE : PConn (E : Set Site)) (hC : C.Nonempty)
    (hH : H ∈ scs (E \ C)) : InH H := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_scs.mp hH
  refine ⟨h1, h3, ?_⟩
  obtain ⟨q, hq⟩ := h1
  have h5 : (H : Set Site) = scomp (C : Set Site)ᶜ q := by
    ext x
    constructor
    · intro hx
      refine ⟨fun hxC => (mem_sdiff.mp (h2 hx)).2 hxC, (h3 q hq x hx).mono (sgr_mono ?_)⟩
      exact fun y hy hyC => (mem_sdiff.mp (h2 hy)).2 hyC
    · intro hx
      refine star_closed_reachable (A := (C : Set Site)ᶜ) (H := (H : Set Site)) ?_ hq hx.2
      intro u hu v hv huv
      exact h4 u hu v (mem_sdiff.mpr ⟨h.star_mem (h2 hu) huv, hv⟩) huv
  rw [h5]
  exact pconn_compl_scomp (h.pconn hE) (coe_nonempty.mpr hC) q

lemma IsSol.hole_disjoint_rim {E C H : Finset Site} (h : IsSol E C) (hH : H ∈ scs (E \ C)) :
    H ⊆ E ∧ Disjoint H (LJ.Low.rim E) :=
  ⟨fun _ hx => (mem_sdiff.mp (scs_subset hH hx)).1, disjoint_left.mpr fun _ hx hr =>
    (mem_sdiff.mp (scs_subset hH hx)).2 (h.rim hr)⟩

lemma rim_nonempty {E : Finset Site} (hE : E.Nonempty) : (rim E).Nonempty := by
  obtain ⟨x, hx⟩ := hE
  obtain ⟨n, hn, hn'⟩ := exists_exit E.finite_toSet (d := (1, 0)) (by decide) (mem_coe.mpr hx)
  refine ⟨x + n • ((1, 0) : Site), mem_rim.mpr ⟨hn n le_rfl, _, hn', ?_⟩⟩
  rw [succ_nsmul, ← add_assoc]
  exact (IsDir.nbr (Or.inl rfl) _).star

lemma IsSol.nonempty {E C : Finset Site} (h : IsSol E C) (hE : E.Nonempty) : C.Nonempty :=
  (rim_nonempty hE).mono h.rim

lemma rim_card_le (E : Finset Site) : (rim E).card ≤ 2 * bd (E : Set Site) := by
  classical
  set S := (E ×ˢ dirs).filter fun e => e.1 + e.2 ∉ E with hS
  have h1 : rim E ⊆ S.image (fun e => e.1) ∪ S.image fun e => e.1 + rot e.2 := by
    intro x hx
    obtain ⟨hxE, y, hy, hxy⟩ := mem_rim.mp hx
    rw [mem_union, mem_image, mem_image]
    rcases star_cases hxy with h | ⟨d, hd, rfl⟩
    · obtain ⟨d, hd, rfl⟩ := nbr_iff_dir.mp h
      exact Or.inl ⟨(x, d), mem_filter.mpr ⟨mem_product.mpr ⟨hxE, mem_dirs.mpr hd⟩, hy⟩, rfl⟩
    · by_cases h : x + d ∈ E
      · refine Or.inr ⟨(x + d, rot d), mem_filter.mpr ⟨mem_product.mpr
          ⟨h, mem_dirs.mpr hd.rot⟩, hy⟩, ?_⟩
        show x + d + rot (rot d) = x
        rw [rot_rot, add_neg_cancel_right]
      · exact Or.inl ⟨(x, d), mem_filter.mpr ⟨mem_product.mpr ⟨hxE, mem_dirs.mpr hd⟩, h⟩, rfl⟩
  calc (rim E).card ≤ _ := card_le_card h1
    _ ≤ (S.image fun e => e.1).card + (S.image fun e => e.1 + rot e.2).card := card_union_le _ _
    _ ≤ S.card + S.card := add_le_add card_image_le card_image_le
    _ = 2 * bd (E : Set Site) := by rw [bd_eq_card]; ring

end LJ.Low
