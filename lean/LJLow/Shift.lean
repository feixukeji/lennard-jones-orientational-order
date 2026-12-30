import LJLow.Sol
import LJLow.Glue

/-!
# Translations of finite sets of sites
-/

namespace LJ.Low

open Finset
open SimpleGraph (Reachable Adj)

/-- The translate `A + x`. -/
def tr (x : Site) (A : Finset Site) : Finset Site := A.map (Equiv.addRight x).toEmbedding

lemma mem_tr {x y : Site} {A : Finset Site} : y ∈ tr x A ↔ y - x ∈ A := by
  rw [tr, mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa using hz
  · intro h
    exact ⟨y - x, h, by simp⟩

lemma add_mem_tr {x y : Site} {A : Finset Site} : y + x ∈ tr x A ↔ y ∈ A := by
  rw [mem_tr, add_sub_cancel_right]

lemma tr_neg_tr (x : Site) (A : Finset Site) : tr (-x) (tr x A) = A := by
  ext y; rw [mem_tr, mem_tr]; simp

lemma tr_tr_neg (x : Site) (A : Finset Site) : tr x (tr (-x) A) = A := by
  ext y; rw [mem_tr, mem_tr]; simp

lemma tr_injective (x : Site) : Function.Injective (tr x) := fun A B h => by
  rw [← tr_neg_tr x A, h, tr_neg_tr]

lemma card_tr (x : Site) (A : Finset Site) : (tr x A).card = A.card := card_map _

lemma tr_sdiff (x : Site) (A B : Finset Site) : tr x (A \ B) = tr x A \ tr x B := by
  ext y; simp only [mem_tr, mem_sdiff]

lemma tr_union (x : Site) (A B : Finset Site) : tr x (A ∪ B) = tr x A ∪ tr x B := by
  ext y; simp only [mem_tr, mem_union]

lemma tr_subset {x : Site} {A B : Finset Site} : tr x A ⊆ tr x B ↔ A ⊆ B := map_subset_map

lemma tr_nonempty {x : Site} {A : Finset Site} : (tr x A).Nonempty ↔ A.Nonempty := map_nonempty

lemma Nbr.shift {u v : Site} (h : Nbr u v) (x : Site) : Nbr (u + x) (v + x) := by
  unfold Nbr at *; simpa using h

lemma Star.shift {u v : Site} (h : Star u v) (x : Site) : Star (u + x) (v + x) := by
  unfold Star at *; simpa using h

lemma bd_tr (x : Site) (A : Finset Site) : bd (tr x A : Set Site) = bd (A : Set Site) := by
  have h : bondsOf (tr x A : Set Site) = (fun e : Site × Site => (e.1 + x, e.2)) ''
      bondsOf (A : Set Site) := by
    ext ⟨y, d⟩
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(y - x, d), ⟨h1, mem_tr.mp h2, fun h => h3 (mem_tr.mpr ?_)⟩, by simp⟩
      have h' : y - x + d ∈ A := h
      have e : y + d - x = y - x + d := by abel
      rw [e]; exact h'
    · rintro ⟨⟨z, d'⟩, ⟨h1, h2, h3⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      refine ⟨h1, add_mem_tr.mpr h2, fun h => h3 ?_⟩
      have h' : z + x + d' ∈ tr x A := h
      have e : z + x + d' = z + d' + x := by abel
      rw [e] at h'; exact add_mem_tr.mp h'
  rw [bd, h, Set.ncard_image_of_injective, bd]
  rintro ⟨y, d⟩ ⟨y', d'⟩ h
  simp only [Prod.mk.injEq, add_left_inj] at h
  exact Prod.ext h.1 h.2

lemma tau_tr (x : Site) (A : Finset Site) :
    tau (gr (tr x A : Set Site)) = tau (gr (A : Set Site)) := by
  have h := tau_comap (Equiv.addRight x).toEmbedding (G := gr (tr x A : Set Site))
    fun u v _ => ⟨u - x, by simp⟩
  rw [← h]
  congr 1
  ext u v
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨add_mem_tr.mp h1, add_mem_tr.mp h2, ?_⟩
    have := h3.shift (-x)
    simpa using this
  · rintro ⟨h1, h2, h3⟩
    exact ⟨add_mem_tr.mpr h1, add_mem_tr.mpr h2, h3.shift x⟩

lemma gr_reach_tr {x : Site} {A : Finset Site} {u v : Site}
    (h : (gr (A : Set Site)).Reachable u v) : (gr (tr x A : Set Site)).Reachable (u + x) (v + x) :=
  h.map (⟨fun u => u + x, fun h => ⟨add_mem_tr.mpr h.1, add_mem_tr.mpr h.2.1, h.2.2.shift x⟩⟩ :
    gr (A : Set Site) →g gr (tr x A : Set Site))

lemma sgr_reach_tr {x : Site} {A : Finset Site} {u v : Site}
    (h : (sgr (A : Set Site)).Reachable u v) : (sgr (tr x A : Set Site)).Reachable (u + x) (v + x) :=
  h.map (⟨fun u => u + x, fun h => ⟨add_mem_tr.mpr h.1, add_mem_tr.mpr h.2.1, h.2.2.shift x⟩⟩ :
    sgr (A : Set Site) →g sgr (tr x A : Set Site))

lemma gr_reach_tr' {x : Site} {A : Finset Site} {u v : Site}
    (h : (gr (tr x A : Set Site)).Reachable u v) : (gr (A : Set Site)).Reachable (u - x) (v - x) := by
  have := gr_reach_tr (x := -x) h
  rwa [tr_neg_tr, ← sub_eq_add_neg, ← sub_eq_add_neg] at this

lemma PConn.tr {A : Finset Site} (h : PConn (A : Set Site)) (x : Site) :
    PConn (tr x A : Set Site) := by
  intro u hu v hv
  have := gr_reach_tr (x := x) (h _ (mem_tr.mp hu) _ (mem_tr.mp hv))
  rwa [sub_add_cancel, sub_add_cancel] at this

lemma SConn.tr {A : Finset Site} (h : SConn (A : Set Site)) (x : Site) :
    SConn (tr x A : Set Site) := by
  intro u hu v hv
  have := sgr_reach_tr (x := x) (h _ (mem_tr.mp hu) _ (mem_tr.mp hv))
  rwa [sub_add_cancel, sub_add_cancel] at this

lemma compl_not_mem_tr {x u : Site} {A : Finset Site} (h : u ∈ (A : Set Site)ᶜ) :
    u + x ∈ (tr x A : Set Site)ᶜ := fun hn => h (add_mem_tr.mp hn)

lemma PConn.tr_compl {A : Finset Site} (h : PConn (A : Set Site)ᶜ) (x : Site) :
    PConn (LJ.Low.tr x A : Set Site)ᶜ := by
  intro u hu v hv
  have hu' : u - x ∈ (A : Set Site)ᶜ := fun hn => hu (mem_tr.mpr hn)
  have hv' : v - x ∈ (A : Set Site)ᶜ := fun hn => hv (mem_tr.mpr hn)
  have h1 := (h _ hu' _ hv').map (⟨fun u => u + x, fun h =>
    ⟨compl_not_mem_tr h.1, compl_not_mem_tr h.2.1, h.2.2.shift x⟩⟩ :
    gr (A : Set Site)ᶜ →g gr (LJ.Low.tr x A : Set Site)ᶜ)
  have h2 : (gr (LJ.Low.tr x A : Set Site)ᶜ).Reachable (u - x + x) (v - x + x) := h1
  rwa [sub_add_cancel, sub_add_cancel] at h2

lemma SConn.tr_compl {A : Finset Site} (h : SConn (A : Set Site)ᶜ) (x : Site) :
    SConn (LJ.Low.tr x A : Set Site)ᶜ := by
  intro u hu v hv
  have hu' : u - x ∈ (A : Set Site)ᶜ := fun hn => hu (mem_tr.mpr hn)
  have hv' : v - x ∈ (A : Set Site)ᶜ := fun hn => hv (mem_tr.mpr hn)
  have h1 := (h _ hu' _ hv').map (⟨fun u => u + x, fun h =>
    ⟨compl_not_mem_tr h.1, compl_not_mem_tr h.2.1, h.2.2.shift x⟩⟩ :
    sgr (A : Set Site)ᶜ →g sgr (LJ.Low.tr x A : Set Site)ᶜ)
  have h2 : (sgr (LJ.Low.tr x A : Set Site)ᶜ).Reachable (u - x + x) (v - x + x) := h1
  rwa [sub_add_cancel, sub_add_cancel] at h2

lemma InH.tr {A : Finset Site} (h : InH A) (x : Site) : InH (LJ.Low.tr x A) :=
  ⟨tr_nonempty.mpr h.1, h.2.1.tr x, h.2.2.tr_compl x⟩

lemma InC.tr {A : Finset Site} (h : InC A) (x : Site) : InC (LJ.Low.tr x A) :=
  ⟨tr_nonempty.mpr h.1, h.2.1.tr x, h.2.2.tr_compl x⟩

lemma rim_tr (x : Site) (E : Finset Site) : rim (tr x E) = tr x (rim E) := by
  ext y
  rw [mem_rim, mem_tr, mem_tr, mem_rim]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨z, hz, h⟩
    refine ⟨z - x, fun hn => hz (mem_tr.mpr hn), ?_⟩
    simpa [sub_eq_add_neg] using h.shift (-x)
  · rintro ⟨z, hz, h⟩
    refine ⟨z + x, fun hn => hz (add_mem_tr.mp hn), ?_⟩
    simpa using h.shift x

lemma IsSol.tr {E C : Finset Site} (h : IsSol E C) (x : Site) :
    IsSol (LJ.Low.tr x E) (LJ.Low.tr x C) := by
  refine ⟨tr_subset.mpr h.sub, ?_, fun u hu v hv huv => ?_⟩
  · rw [rim_tr]; exact tr_subset.mpr h.rim
  · have := gr_reach_tr (x := x) (h.conn _ (mem_tr.mp hu) _ (mem_tr.mp hv) (gr_reach_tr' huv))
    rwa [sub_add_cancel, sub_add_cancel] at this

lemma scs_tr (x : Site) (A : Finset Site) : scs (tr x A) = (scs A).image (tr x) := by
  have key : ∀ (x : Site) (A H : Finset Site), H ∈ scs A → tr x H ∈ scs (tr x A) := by
    intro x A H hH
    obtain ⟨h1, h2, h3, h4⟩ := mem_scs.mp hH
    refine mem_scs.mpr ⟨tr_nonempty.mpr h1, tr_subset.mpr h2, h3.tr x, ?_⟩
    intro u hu v hv huv
    refine mem_tr.mpr (h4 _ (mem_tr.mp hu) _ (mem_tr.mp hv) ?_)
    simpa [sub_eq_add_neg] using huv.shift (-x)
  ext H
  rw [mem_image]
  constructor
  · intro h
    refine ⟨tr (-x) H, ?_, tr_tr_neg x H⟩
    have := key (-x) _ _ h
    rwa [tr_neg_tr] at this
  · rintro ⟨K, hK, rfl⟩
    exact key x A K hK

end LJ.Low
