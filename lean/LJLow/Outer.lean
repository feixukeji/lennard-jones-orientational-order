import LJLow.Sol
import LJLow.HardCore

/-!
# Hulls of clusters, and gases of nested sets

A cluster is a finite nonempty connected set `C`.  Its hull `Ĉ` is the unique `Λ ∈ 𝒞` with
`C ∈ 𝒮(Λ)` (`exists_hull`, `hull_unique`; Lemma 14.2 (b)).

* `outer_form`: a gas of pairwise non-adjacent clusters is a gas of pairwise non-adjacent sets of the
  class `𝒞`, with the weights `F` of (14.4); this is Lemma 14.3.
* `gas_nested`: the two forms of the sum `Z'` in (14.12).
-/

namespace LJ.Low

open Finset
open SimpleGraph (Reachable Adj reachable_iff_reflTransGen)

/-- Disjoint and not adjacent. -/
def Far (A B : Finset Site) : Prop := Disjoint A B ∧ ∀ x ∈ A, ∀ y ∈ B, ¬ Nbr x y

lemma Far.symm {A B : Finset Site} (h : Far A B) : Far B A :=
  ⟨h.1.symm, fun x hx y hy hxy => h.2 y hy x hx hxy.symm⟩

lemma Far.mono {A B A' B' : Finset Site} (h : Far A B) (hA : A' ⊆ A) (hB : B' ⊆ B) : Far A' B' :=
  ⟨disjoint_of_subset_left hA (disjoint_of_subset_right hB h.1),
    fun x hx y hy => h.2 x (hA hx) y (hB hy)⟩

lemma not_far_self {A : Finset Site} (hA : A.Nonempty) : ¬ Far A A := fun h => by
  obtain ⟨x, hx⟩ := hA
  exact disjoint_left.mp h.1 hx hx

open Classical in
/-- `W ∖ ∂W`. -/
noncomputable def intr (W : Finset Site) : Finset Site := W.filter fun x => ∀ y, Nbr x y → y ∈ W

lemma mem_intr {W : Finset Site} {x : Site} : x ∈ intr W ↔ x ∈ W ∧ ∀ y, Nbr x y → y ∈ W := by
  classical
  rw [intr, mem_filter]

lemma intr_subset (W : Finset Site) : intr W ⊆ W := fun _ h => (mem_intr.mp h).1

lemma intr_mono {W W' : Finset Site} (h : W ⊆ W') : intr W ⊆ intr W' := fun x hx =>
  mem_intr.mpr ⟨h (mem_intr.mp hx).1, fun y hy => h ((mem_intr.mp hx).2 y hy)⟩

lemma card_lt_of_subset_intr {A B : Finset Site} (hB : B.Nonempty) (h : A ⊆ intr B) :
    A.card < B.card := by
  obtain ⟨x, hx⟩ := hB
  obtain ⟨n, hn, hn'⟩ := exists_exit B.finite_toSet (d := (1, 0)) (by decide) (mem_coe.mpr hx)
  refine card_lt_card ⟨h.trans (intr_subset B), fun hs => ?_⟩
  refine hn' ((mem_intr.mp (h (hs (hn n le_rfl)))).2 _ ?_)
  rw [succ_nsmul, ← add_assoc]
  exact (show IsDir (1, 0) by simp [IsDir]).nbr _

/-- Clusters. -/
def Cl (C : Finset Site) : Prop := C.Nonempty ∧ PConn (C : Set Site)

/-- A `*`-path which avoids `C ⊇ ∂*Λ` does not cross the boundary of `Λ`. -/
lemma no_cross {Λ C : Finset Site} (h : rim Λ ⊆ C) {A : Set Site} (hA : ∀ x ∈ A, x ∉ C) {x y : Site}
    (hxy : (sgr A).Reachable x y) : x ∈ Λ ↔ y ∈ Λ := by
  rw [reachable_iff_reflTransGen] at hxy
  induction hxy with
  | refl => rfl
  | @tail u v _ huv ih =>
    rw [ih]
    constructor
    · intro hu
      exact mem_of_not_rim hu (fun hr => hA u huv.1 (h hr)) huv.2.2
    · intro hv
      exact mem_of_not_rim hv (fun hr => hA v huv.2.1 (h hr)) huv.2.2.symm

lemma exists_outside (A B : Finset Site) : ∃ x : Site, x ∉ A ∧ x ∉ B := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (A ∪ B)
  rw [mem_union, not_or] at hx
  exact ⟨x, hx⟩

/-- If the complement of `Λ` is `*`-connected and avoids `C ⊇ ∂*Λ'`, then `Λ' ⊆ Λ`. -/
lemma subset_of_rim {W Λ' C : Finset Site} (hW : SConn (W : Set Site)ᶜ) (hWC : C ⊆ W)
    (h : rim Λ' ⊆ C) : Λ' ⊆ W := by
  obtain ⟨z, hz, hz'⟩ := exists_outside W Λ'
  intro x hx
  by_contra hxW
  exact hz' ((no_cross h (A := (W : Set Site)ᶜ) (fun u hu hC => hu (hWC hC)) (hW x hxW z hz)).mp hx)

/-- The hull of a cluster is unique. -/
theorem hull_unique {Λ Λ' C : Finset Site} (hΛ : InC Λ) (hΛ' : InC Λ') (h : IsSol Λ C)
    (h' : IsSol Λ' C) : Λ = Λ' :=
  Subset.antisymm (subset_of_rim hΛ'.2.2 h'.sub h.rim) (subset_of_rim hΛ.2.2 h.sub h'.rim)

/-- Every cluster has a hull. -/
theorem exists_hull {C : Finset Site} (hC : Cl C) : ∃ Λ, InC Λ ∧ IsSol Λ C := by
  classical
  induction hn : bd (C : Set Site) using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    subst hn
    by_cases hS : SConn (C : Set Site)ᶜ
    · exact ⟨C, ⟨hC.1, hC.2, hS⟩, isSol_self C⟩
    · obtain ⟨q, hq, hH⟩ := exists_finite_scomp C.finite_toSet hS
      set H := scomp (C : Set Site)ᶜ q with hHdef
      have h1 : bd (C : Set Site) = bd ((C : Set Site) ∪ H) + bd H := bd_fill C.finite_toSet q hH
      have h2 : 4 ≤ bd H := four_le_bd hH ⟨q, self_mem_compOf hq⟩
      set C' : Finset Site := C ∪ hH.toFinset with hC'
      have h3 : (C' : Set Site) = (C : Set Site) ∪ H := by rw [hC', coe_union, Set.Finite.coe_toFinset]
      have h4 : PConn (C' : Set Site) := by
        rw [h3]; exact pconn_fill hC.2 (coe_nonempty.mpr hC.1) q
      have h5 : bd (C' : Set Site) < bd (C : Set Site) := by rw [h3]; omega
      obtain ⟨Λ, hΛ, hsol⟩ := ih _ h5 ⟨hC.1.mono subset_union_left, h4⟩ rfl
      refine ⟨Λ, hΛ, hsol.trans ⟨subset_union_left, fun x hx => ?_, fun x hx y hy _ => hC.2 x hx y hy⟩⟩
      obtain ⟨h6, y, hy, hxy⟩ := mem_rim.mp hx
      rw [mem_union, not_or, Set.Finite.mem_toFinset] at hy
      rcases mem_union.mp h6 with h7 | h7
      · exact h7
      · exact absurd (compOf_adj ((Set.Finite.mem_toFinset _).mp h7) (show y ∈ (C : Set Site)ᶜ from hy.1)
          hxy) hy.2

/-- The dichotomy for a cluster `C'` which is not adjacent to `C`. -/
theorem dichotomy {Λ Λ' C C' : Finset Site} (h : IsSol Λ C) (hΛ : InC Λ) (hC' : Cl C')
    (h' : IsSol Λ' C') (hfar : Far C C') :
    (∃ H ∈ scs (Λ \ C), C' ⊆ intr H) ∨ Far Λ Λ' ∨ Λ.card < Λ'.card := by
  classical
  by_cases hm : ∃ x ∈ C', x ∈ Λ
  · left
    obtain ⟨x, hx, hxΛ⟩ := hm
    have hav : ∀ u ∈ (C' : Set Site), u ∉ C := fun u hu hu' => disjoint_left.mp hfar.1 hu' hu
    have hsub : ∀ y ∈ C', y ∈ Λ \ C := fun y hy =>
      mem_sdiff.mpr ⟨(no_cross h.rim hav (hC'.2.sconn x hx y hy)).mp hxΛ, hav y hy⟩
    obtain ⟨H, hH, hxH⟩ := exists_scs (hsub x hx)
    refine ⟨H, hH, fun y hy => ?_⟩
    have hyH : y ∈ H := by
      have h1 := hC'.2.sconn x hx y hy
      exact star_closed_reachable (A := (Λ \ C : Finset Site)) (H := (H : Set Site))
        (mem_scs.mp hH).2.2.2 hxH (h1.mono (sgr_mono fun u hu => hsub u hu))
    refine mem_intr.mpr ⟨hyH, fun z hyz => ?_⟩
    have hzΛ : z ∈ Λ := h.star_mem (hsub y hy) hyz.star
    have hzC : z ∉ C := fun hz => hfar.2 z hz y hy hyz.symm
    exact (mem_scs.mp hH).2.2.2 y hyH z (mem_sdiff.mpr ⟨hzΛ, hzC⟩) hyz.star
  · right
    push Not at hm
    by_cases hm' : ∃ x ∈ Λ, x ∈ Λ'
    · right
      obtain ⟨x, hx, hxΛ'⟩ := hm'
      have hav : ∀ u ∈ (Λ : Set Site), u ∉ C' := fun u hu hu' => hm u hu' hu
      have hsub : ∀ y ∈ Λ, y ∈ Λ' := fun y hy =>
        (no_cross h'.rim hav (hΛ.2.1.sconn x hx y hy)).mp hxΛ'
      obtain ⟨c, hc⟩ := hC'.1
      exact card_lt_card ⟨hsub, fun hs => hm c hc (hs (h'.sub hc))⟩
    · left
      push Not at hm'
      refine ⟨disjoint_left.mpr hm', fun x hx y hy hxy => ?_⟩
      have h1 : x ∈ C := h.rim (mem_rim.mpr ⟨hx, y, fun hy' => hm' y hy' hy, hxy.star⟩)
      have h2 : y ∈ C' := h'.rim (mem_rim.mpr ⟨hy, x, hm' x hx, hxy.symm.star⟩)
      exact hfar.2 x h1 y h2 hxy

lemma far_of_hole {Λ C C' H : Finset Site} (hH : H ∈ scs (Λ \ C)) (h : C' ⊆ intr H) :
    Far C C' := by
  have h1 : ∀ x ∈ C, x ∉ H := fun x hx hxH => (mem_sdiff.mp (scs_subset hH hxH)).2 hx
  refine ⟨disjoint_left.mpr fun x hx hx' => h1 x hx (intr_subset H (h hx')), fun x hx y hy hxy => ?_⟩
  exact h1 x hx ((mem_intr.mp (h hy)).2 x hxy.symm)

/-! ### Families -/

open Classical in
/-- The sets `Λ ∈ 𝒞`, `Λ ⊆ W ∖ ∂W`. -/
noncomputable def cs (W : Finset Site) : Finset (Finset Site) := (intr W).powerset.filter InC

lemma mem_cs {W Λ : Finset Site} : Λ ∈ cs W ↔ Λ ⊆ intr W ∧ InC Λ := by
  classical
  rw [cs, mem_filter, mem_powerset]

/-- Families in `𝒞` which contain with `Λ` all `Λ' ⊆ Λ ∖ ∂Λ`. -/
def Closed (T : Finset (Finset Site)) : Prop :=
  (∀ Λ ∈ T, InC Λ) ∧ ∀ Λ ∈ T, ∀ Λ', InC Λ' → Λ' ⊆ intr Λ → Λ' ∈ T

lemma closed_cs (W : Finset Site) : Closed (cs W) :=
  ⟨fun _ h => (mem_cs.mp h).2, fun Λ hΛ _ h' h => mem_cs.mpr
    ⟨h.trans ((intr_subset Λ).trans (mem_cs.mp hΛ).1), h'⟩⟩

lemma Closed.erase {T : Finset (Finset Site)} (h : Closed T) {Λ : Finset Site}
    (hmax : ∀ Λ' ∈ T, Λ'.card ≤ Λ.card) : Closed (T.erase Λ) := by
  refine ⟨fun Λ' h' => h.1 Λ' (mem_of_mem_erase h'), fun Λ₁ h₁ Λ₂ h₂ hs => ?_⟩
  have h3 := mem_of_mem_erase h₁
  refine mem_erase.mpr ⟨?_, h.2 Λ₁ h3 Λ₂ h₂ hs⟩
  rintro rfl
  have := card_lt_of_subset_intr (h.1 Λ₁ h3).1 hs
  have := hmax Λ₁ h3
  omega

open Classical in
lemma Closed.far {T : Finset (Finset Site)} (h : Closed T) (Λ : Finset Site) :
    Closed (T.filter (Far Λ)) := by
  refine ⟨fun Λ' h' => h.1 Λ' (mem_filter.mp h').1, fun Λ₁ h₁ Λ₂ h₂ hs => ?_⟩
  obtain ⟨h3, h4⟩ := mem_filter.mp h₁
  exact mem_filter.mpr ⟨h.2 Λ₁ h3 Λ₂ h₂ hs, h4.mono (Subset.refl _) (hs.trans (intr_subset _))⟩

/-- The clusters with hull in the family. -/
noncomputable def clus (T : Finset (Finset Site)) : Finset (Finset Site) := T.biUnion Sol

lemma mem_clus {T : Finset (Finset Site)} {C : Finset Site} :
    C ∈ clus T ↔ ∃ Λ ∈ T, IsSol Λ C := by
  rw [clus, mem_biUnion]
  simp_rw [mem_Sol]

lemma Closed.cl {T : Finset (Finset Site)} (h : Closed T) {C : Finset Site} (hC : C ∈ clus T) :
    Cl C := by
  obtain ⟨Λ, hΛ, hs⟩ := mem_clus.mp hC
  exact ⟨hs.nonempty (h.1 Λ hΛ).1, hs.pconn (h.1 Λ hΛ).2.1⟩

/-- The clusters with hull `⊆ W ∖ ∂W` are the clusters `⊆ W ∖ ∂W`. -/
lemma mem_clus_cs {W C : Finset Site} (hW : SConn (W : Set Site)ᶜ) :
    C ∈ clus (cs W) ↔ Cl C ∧ C ⊆ intr W := by
  constructor
  · intro h
    refine ⟨(closed_cs W).cl h, ?_⟩
    obtain ⟨Λ, hΛ, hs⟩ := mem_clus.mp h
    exact hs.sub.trans (mem_cs.mp hΛ).1
  · rintro ⟨h1, h2⟩
    obtain ⟨Λ, hΛ, hs⟩ := exists_hull h1
    have h3 : Λ ⊆ W := subset_of_rim hW (h2.trans (intr_subset W)) hs.rim
    refine mem_clus.mpr ⟨Λ, mem_cs.mpr ⟨fun x hx => mem_intr.mpr ⟨h3 hx, fun y hxy => ?_⟩, hΛ⟩, hs⟩
    by_contra hy
    have h4 : x ∈ C := hs.rim (mem_rim.mpr ⟨hx, y, fun hy' => hy (h3 hy'), hxy.star⟩)
    exact hy ((mem_intr.mp (h2 h4)).2 y hxy)

section gases

variable {P : Type*} [DecidableEq P] {R : P → P → Prop} {K : P → ℝ}

open Classical in
/-- Adding a set of mutually incompatible elements. -/
lemma gas_union_excl (hR : ∀ a b, R a b → R b a) {S T : Finset P} (hd : Disjoint S T)
    (h : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ R a b) :
    gas R K (S ∪ T) = gas R K S + ∑ a ∈ T, K a * gas R K (S.filter (R a)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [disjoint_insert_right] at hd
    have ih' := ih hd.2 fun b hb c hc => h b (mem_insert_of_mem hb) c (mem_insert_of_mem hc)
    have h1 : a ∉ S ∪ T := by rw [mem_union, not_or]; exact ⟨hd.1, ha⟩
    have h2 : (S ∪ T).filter (R a) = S.filter (R a) := by
      rw [filter_union, filter_false_of_mem (s := T) fun b hb => h a (mem_insert_self _ _) b
        (mem_insert_of_mem hb) fun h => ha (h ▸ hb), union_empty]
    rw [union_insert, gas_insert hR h1, h2, ih', sum_insert ha]
    ring

/-- A family of mutually compatible sets. -/
lemma gas_biUnion {ι : Type*} [DecidableEq ι] (hR : ∀ a b, R a b → R b a) (I : Finset ι)
    (T : ι → Finset P) (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (T i) (T j))
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, R a b) :
    gas R K (I.biUnion T) = ∏ i ∈ I, gas R K (T i) := by
  induction I using Finset.induction_on with
  | empty => simp [gas_empty]
  | @insert i I hi ih =>
    have ih' := ih (fun j hj k hk => hd j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
      fun j hj k hk => h j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)
    have hne : ∀ j ∈ I, i ≠ j := fun j hj h => hi (h ▸ hj)
    rw [biUnion_insert, gas_union hR, ih', prod_insert hi]
    · rw [disjoint_biUnion_right]
      exact fun j hj => hd i (mem_insert_self _ _) j (mem_insert_of_mem hj) (hne j hj)
    · intro a ha b hb
      obtain ⟨j, hj, hbj⟩ := mem_biUnion.mp hb
      exact h i (mem_insert_self _ _) j (mem_insert_of_mem hj) (hne j hj) a ha b hbj

end gases

/-- The partition function of the clusters in `W ∖ ∂W`. -/
noncomputable def Zc (w : Finset Site → ℝ) (W : Finset Site) : ℝ := gas Far w (clus (cs W))

/-- The weights `F(Λ)`. -/
noncomputable def Fc (w : Finset Site → ℝ) (Λ : Finset Site) : ℝ :=
  ∑ C ∈ Sol Λ, w C * ∏ H ∈ scs (Λ \ C), Zc w H

lemma one_le_Zc {w : Finset Site → ℝ} (hw : ∀ C, 0 ≤ w C) (W : Finset Site) : 1 ≤ Zc w W :=
  one_le_gas hw _

lemma Fc_nonneg {w : Finset Site → ℝ} (hw : ∀ C, 0 ≤ w C) (Λ : Finset Site) : 0 ≤ Fc w Λ :=
  sum_nonneg fun C _ => mul_nonneg (hw C)
    (prod_nonneg fun H _ => zero_le_one.trans (one_le_Zc hw H))

/-- **Lemma 14.3.** -/
theorem outer_form (w : Finset Site → ℝ) (T : Finset (Finset Site)) (hT : Closed T) :
    gas Far w (clus T) = gas Far (Fc w) T := by
  classical
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    subst hn
    rcases T.eq_empty_or_nonempty with rfl | hne
    · have : clus ∅ = ∅ := rfl
      rw [this, gas_empty, gas_empty]
    obtain ⟨Λ, hΛT, hmax⟩ := exists_max_image T card hne
    have hΛ := hT.1 Λ hΛT
    set T' := T.erase Λ with hT'
    have hlt : T'.card < T.card := card_erase_lt_of_mem hΛT
    have hTc : Closed T' := hT.erase hmax
    have hTi : insert Λ T' = T := insert_erase hΛT
    have h1 : clus T = clus T' ∪ Sol Λ := by
      rw [← hTi, clus, biUnion_insert, union_comm]; rfl
    have h2 : Disjoint (clus T') (Sol Λ) := by
      rw [disjoint_left]
      intro C hC hC'
      obtain ⟨Λ', hΛ', hs⟩ := mem_clus.mp hC
      exact (mem_erase.mp hΛ').1 (hull_unique (hTc.1 Λ' hΛ') hΛ hs (mem_Sol.mp hC'))
    have h3 : ∀ C ∈ Sol Λ, ∀ C' ∈ Sol Λ, C ≠ C' → ¬ Far C C' := by
      intro C hC C' hC' _ hf
      obtain ⟨x, hx⟩ := rim_nonempty hΛ.1
      exact disjoint_left.mp hf.1 ((mem_Sol.mp hC).rim hx) ((mem_Sol.mp hC').rim hx)
    rw [h1, gas_union_excl (fun _ _ h => h.symm) h2 h3, ← hTi,
      gas_insert (fun _ _ h => h.symm) (notMem_erase Λ T), ih _ hlt T' hTc rfl, Fc, sum_mul]
    congr 1
    refine sum_congr rfl fun C hC => ?_
    rw [mem_Sol] at hC
    set T₁ := T'.filter (Far Λ) with hT₁
    have hT₁c : Closed T₁ := hTc.far Λ
    have hHS : ∀ H ∈ scs (Λ \ C), SConn (H : Set Site)ᶜ := fun H hH =>
      (hC.inH hΛ.2.1 (hC.nonempty hΛ.1) hH).2.2.sconn
    -- the clusters which are compatible with `C`
    have h4 : (clus T').filter (Far C) = clus T₁ ∪ (scs (Λ \ C)).biUnion fun H => clus (cs H) := by
      ext C'
      rw [mem_filter, mem_union, mem_biUnion]
      constructor
      · rintro ⟨h5, h6⟩
        obtain ⟨Λ', hΛ', hs⟩ := mem_clus.mp h5
        rcases dichotomy hC hΛ (hTc.cl h5) hs h6 with ⟨H, hH, h7⟩ | h7 | h7
        · exact Or.inr ⟨H, hH, (mem_clus_cs (hHS H hH)).mpr ⟨hTc.cl h5, h7⟩⟩
        · exact Or.inl (mem_clus.mpr ⟨Λ', mem_filter.mpr ⟨hΛ', h7⟩, hs⟩)
        · have := hmax Λ' (mem_of_mem_erase hΛ')
          omega
      · rintro (h5 | ⟨H, hH, h5⟩)
        · obtain ⟨Λ', hΛ', hs⟩ := mem_clus.mp h5
          obtain ⟨h6, h7⟩ := mem_filter.mp hΛ'
          exact ⟨mem_clus.mpr ⟨Λ', h6, hs⟩, h7.mono hC.sub hs.sub⟩
        · refine ⟨?_, far_of_hole hH ((mem_clus_cs (hHS H hH)).mp h5).2⟩
          obtain ⟨Λ', hΛ', hs⟩ := mem_clus.mp h5
          obtain ⟨h6, h7⟩ := mem_cs.mp hΛ'
          have h8 : Λ' ⊆ intr Λ := h6.trans (intr_mono (hC.hole_disjoint_rim hH).1)
          refine mem_clus.mpr ⟨Λ', mem_erase.mpr ⟨?_, hT.2 Λ hΛT Λ' h7 h8⟩, hs⟩
          rintro rfl
          exact (card_lt_of_subset_intr hΛ.1 h8).false
    have h5 : ∀ H ∈ scs (Λ \ C), ∀ C' ∈ clus (cs H), C' ⊆ intr H ∧ C'.Nonempty := fun H hH C' hC' =>
      ⟨((mem_clus_cs (hHS H hH)).mp hC').2, ((mem_clus_cs (hHS H hH)).mp hC').1.1⟩
    have h6 : ∀ C₁ ∈ clus T₁, ∀ C₂ ∈ (scs (Λ \ C)).biUnion fun H => clus (cs H), Far C₁ C₂ := by
      intro C₁ hC₁ C₂ hC₂
      obtain ⟨H, hH, hC₂'⟩ := mem_biUnion.mp hC₂
      obtain ⟨Λ₁, hΛ₁, hs₁⟩ := mem_clus.mp hC₁
      exact ((mem_filter.mp hΛ₁).2.mono (((h5 H hH C₂ hC₂').1.trans (intr_subset H)).trans
        (hC.hole_disjoint_rim hH).1) hs₁.sub).symm
    have h7 : ∀ H ∈ scs (Λ \ C), ∀ H' ∈ scs (Λ \ C), H ≠ H' →
        ∀ C₁ ∈ clus (cs H), ∀ C₂ ∈ clus (cs H'), Far C₁ C₂ := by
      intro H hH H' hH' hne' C₁ hC₁ C₂ hC₂
      have h8 := (h5 H hH C₁ hC₁).1
      have h9 := (h5 H' hH' C₂ hC₂).1.trans (intr_subset H')
      refine ⟨disjoint_of_subset_left (h8.trans (intr_subset H)) (disjoint_of_subset_right h9
        (scs_disjoint hH hH' hne')), fun x hx y hy hxy => ?_⟩
      exact scs_not_star hH hH' hne' (intr_subset H (h8 hx)) (h9 hy) hxy.star
    have hdis : ∀ {S S' : Finset (Finset Site)}, (∀ C ∈ S', C.Nonempty) →
        (∀ C ∈ S, ∀ C' ∈ S', Far C C') → Disjoint S S' := by
      intro S S' hS h
      exact disjoint_left.mpr fun C hC hC' => not_far_self (hS C hC') (h C hC C hC')
    have h8 : ∀ C₂ ∈ (scs (Λ \ C)).biUnion fun H => clus (cs H), C₂.Nonempty := by
      intro C₂ hC₂
      obtain ⟨H, hH, hC₂'⟩ := mem_biUnion.mp hC₂
      exact (h5 H hH C₂ hC₂').2
    rw [h4, gas_union (fun _ _ h => h.symm) (hdis h8 h6) h6,
      gas_biUnion (fun _ _ h => h.symm) _ _ (fun H hH H' hH' hne' =>
        hdis (fun C₂ hC₂ => (h5 H' hH' C₂ hC₂).2) (h7 H hH H' hH' hne')) h7,
      ih _ ((card_le_card (filter_subset _ _)).trans_lt hlt) T₁ hT₁c rfl]
    show w C * (gas Far (Fc w) T₁ * ∏ H ∈ scs (Λ \ C), Zc w H) = _
    ring

lemma Zc_eq (w : Finset Site → ℝ) (W : Finset Site) : Zc w W = gas Far (Fc w) (cs W) :=
  outer_form w _ (closed_cs W)

/-! ### Nested sets -/

/-- Compatible sets of the class `𝒞`: far or nested. -/
def Comp (Λ Λ' : Finset Site) : Prop := Far Λ Λ' ∨ Λ ⊆ intr Λ' ∨ Λ' ⊆ intr Λ

lemma Comp.symm {Λ Λ' : Finset Site} (h : Comp Λ Λ') : Comp Λ' Λ := by
  rcases h with h | h | h
  exacts [Or.inl h.symm, Or.inr (Or.inr h), Or.inr (Or.inl h)]

open Classical in
/-- The two forms of `Z'`. -/
theorem gas_nested (K : Finset Site → ℝ) (T : Finset (Finset Site)) (hT : Closed T) :
    gas Comp K T = gas Far (fun Λ => K Λ * gas Comp K (cs Λ)) T := by
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    subst hn
    rcases T.eq_empty_or_nonempty with rfl | hne
    · rw [gas_empty, gas_empty]
    obtain ⟨Λ, hΛT, hmax⟩ := exists_max_image T card hne
    have hΛ := hT.1 Λ hΛT
    set T' := T.erase Λ with hT'
    have hlt : T'.card < T.card := card_erase_lt_of_mem hΛT
    have hTc : Closed T' := hT.erase hmax
    have hTi : insert Λ T' = T := insert_erase hΛT
    have h1 : T'.filter (Comp Λ) = cs Λ ∪ T'.filter (Far Λ) := by
      ext Λ'
      rw [mem_filter, mem_union, mem_filter, mem_cs]
      constructor
      · rintro ⟨h1, h2 | h2 | h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · have h3 := card_lt_of_subset_intr (hTc.1 Λ' h1).1 h2
          have h4 := hmax Λ' (mem_of_mem_erase h1)
          omega
        · exact Or.inl ⟨h2, hTc.1 Λ' h1⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · refine ⟨mem_erase.mpr ⟨?_, hT.2 Λ hΛT Λ' h2 h1⟩, Or.inr (Or.inr h1)⟩
          rintro rfl
          exact (card_lt_of_subset_intr hΛ.1 h1).false
        · exact ⟨h1, Or.inl h2⟩
    have h2 : ∀ a ∈ cs Λ, ∀ b ∈ T'.filter (Far Λ), Comp a b := by
      intro a ha b hb
      exact Or.inl ((mem_filter.mp hb).2.mono ((mem_cs.mp ha).1.trans (intr_subset Λ))
        (Subset.refl _))
    have h3 : Disjoint (cs Λ) (T'.filter (Far Λ)) := by
      rw [disjoint_left]
      intro a ha hb
      have h4 := (mem_filter.mp hb).2.mono ((mem_cs.mp ha).1.trans (intr_subset Λ)) (Subset.refl a)
      exact not_far_self (mem_cs.mp ha).2.1 h4
    rw [← hTi, gas_insert (fun _ _ h => h.symm) (notMem_erase Λ T),
      gas_insert (fun _ _ h => h.symm) (notMem_erase Λ T), h1, gas_union (fun _ _ h => h.symm) h3 h2,
      ih _ hlt T' hTc rfl, ih _ ((card_le_card (filter_subset _ _)).trans_lt hlt) _ (hTc.far Λ) rfl]
    ring

end LJ.Low
