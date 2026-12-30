import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.NAry
import Mathlib.Tactic.Ring

/-!
# Spanning forests

`tau G` is the number of the maximal spanning forests of `G`, i.e. of the acyclic subgraphs with the
same connected components.  For a connected graph this is the number of spanning trees, in general
it is the product of these numbers over the components (Section 13.1 of the paper).

* `tau_sup_edge_le`: adding an edge `xy` multiplies `tau` by at most `1 + d` if `x`, `y` are joined
  by a walk of length `d` (the second case of (13.1), with the bound `R ≤ dist`);
* `tau_sup_edge_of_not_reachable`: adding an edge between two components does not change `tau`;
* `tau_sup_le_mul`: `tau` of a disjoint union.
-/

namespace LJ.Low

open SimpleGraph

variable {V : Type*}

/-- `T` is an acyclic subgraph of `G` with the same connected components. -/
structure IsSpanForest (G T : SimpleGraph V) : Prop where
  le : T ≤ G
  acyclic : T.IsAcyclic
  reach : ∀ u v, G.Adj u v → T.Reachable u v

/-- The number of maximal spanning forests. -/
noncomputable def tau (G : SimpleGraph V) : ℕ := {T | IsSpanForest G T}.ncard

lemma IsSpanForest.reachable {G T : SimpleGraph V} (h : IsSpanForest G T) {u v : V}
    (huv : G.Reachable u v) : T.Reachable u v := by
  rw [reachable_iff_reflTransGen] at huv
  induction huv with
  | refl => exact Reachable.refl _
  | tail _ hbc ih => exact ih.trans (h.reach _ _ hbc)

lemma finite_spanForest {G : SimpleGraph V} (hG : G.edgeSet.Finite) :
    {T | IsSpanForest G T}.Finite := by
  refine Set.Finite.of_finite_image (f := fun T => T.edgeSet) ?_
    (fun T _ T' _ h => edgeSet_injective h)
  refine hG.finite_subsets.subset ?_
  rintro _ ⟨T, hT, rfl⟩
  exact edgeSet_mono hT.le

/-- For a connected graph the spanning forests are the spanning trees. -/
lemma isSpanForest_iff_isTree {G : SimpleGraph V} (hG : G.Connected) (T : SimpleGraph V) :
    IsSpanForest G T ↔ T ≤ G ∧ T.IsTree := by
  constructor
  · intro h
    refine ⟨h.le, ⟨?_, h.acyclic⟩⟩
    have := hG.nonempty
    exact ⟨fun u v => h.reachable (hG.preconnected u v)⟩
  · rintro ⟨h, hT⟩
    exact ⟨h, hT.isAcyclic, fun u v _ => hT.connected.preconnected u v⟩

lemma tau_pos {G : SimpleGraph V} (hG : G.edgeSet.Finite) : 0 < tau G := by
  rw [tau, Set.ncard_pos (finite_spanForest hG)]
  obtain ⟨T, hT, hmax⟩ : ∃ T, (T ≤ G ∧ T.IsAcyclic) ∧
      ∀ T', T' ≤ G ∧ T'.IsAcyclic → T ≤ T' → T' ≤ T := by
    have hfin : {T : SimpleGraph V | T ≤ G ∧ T.IsAcyclic}.Finite := by
      refine Set.Finite.of_finite_image (f := fun T => T.edgeSet) ?_
        (fun T _ T' _ h => edgeSet_injective h)
      refine hG.finite_subsets.subset ?_
      rintro _ ⟨T, hT, rfl⟩
      exact edgeSet_mono hT.1
    obtain ⟨T, hT⟩ := hfin.exists_maximal ⟨⊥, bot_le, isAcyclic_bot⟩
    exact ⟨T, hT.prop, fun T' h h' => hT.le_of_ge h h'⟩
  refine ⟨T, hT.1, hT.2, fun u v huv => ?_⟩
  by_contra hr
  have h1 := hmax (T ⊔ edge u v) ⟨sup_le hT.1 (by
    rw [edge_le_iff]; exact Or.inr huv), hT.2.sup_edge_of_not_reachable hr⟩ le_sup_left
  have h2 : (T ⊔ edge u v).Adj u v := by
    rw [sup_adj, edge_adj]
    exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv.ne⟩
  exact hr (h1 h2).reachable

/-- Reachability after adding one edge. -/
lemma reachable_sup_edge {T : SimpleGraph V} {x y v : V} (h : (T ⊔ edge x y).Reachable x v) :
    T.Reachable x v ∨ T.Reachable y v := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Or.inl (Reachable.refl _)
  | @tail b c _ hbc ih =>
    rw [sup_adj, edge_adj] at hbc
    rcases hbc with hbc | ⟨⟨_, h⟩ | ⟨_, h⟩, _⟩
    · exact ih.imp (fun h => h.trans hbc.reachable) (fun h => h.trans hbc.reachable)
    · exact Or.inr (h ▸ Reachable.refl _)
    · exact Or.inl (h ▸ Reachable.refl _)

lemma reachable_mono_of_adj {G H : SimpleGraph V} (h : ∀ u v, G.Adj u v → H.Reachable u v)
    {u v : V} (huv : G.Reachable u v) : H.Reachable u v := by
  rw [reachable_iff_reflTransGen] at huv
  induction huv with
  | refl => exact Reachable.refl _
  | tail _ hbc ih => exact ih.trans (h _ _ hbc)

lemma deleteEdge_sup_edge {T : SimpleGraph V} {x y : V} (h : T.Adj x y) :
    T.deleteEdges {s(x, y)} ⊔ edge x y = T := by
  ext u v
  simp only [sup_adj, deleteEdges_adj, edge_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
    · exact h
    · exact h
    · exact h.symm
  · intro huv
    by_cases hc : u = x ∧ v = y ∨ u = y ∧ v = x
    · refine Or.inr ⟨?_, huv.ne⟩
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨huv, hc⟩

lemma sup_edge_deleteEdge {T : SimpleGraph V} {x y : V} (h : ¬ T.Adj x y) :
    (T ⊔ edge x y).deleteEdges {s(x, y)} = T := by
  ext u v
  simp only [sup_adj, deleteEdges_adj, edge_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨h1 | ⟨h1, _⟩, h2⟩
    · exact h1
    · exact absurd (by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) h2
  · intro huv
    refine ⟨Or.inl huv, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h huv
    · exact h huv.symm

lemma IsSpanForest.not_reachable_delete {T : SimpleGraph V} (hT : T.IsAcyclic) {x y : V}
    (h : T.Adj x y) : ¬ (T.deleteEdges {s(x, y)}).Reachable x y := by
  have := isAcyclic_iff_forall_adj_isBridge.mp hT h
  rwa [isBridge_iff] at this

/-- (13.1), second case, with `dist` in place of the effective resistance. -/
theorem tau_sup_edge_le {G : SimpleGraph V} (hG : G.edgeSet.Finite) {x y : V} (p : G.Walk x y) :
    tau (G ⊔ edge x y) ≤ (1 + p.length) * tau G := by
  classical
  have hG' : (G ⊔ edge x y).edgeSet.Finite := by
    rw [edgeSet_sup]
    refine hG.union ((Set.finite_singleton s(x, y)).subset ?_)
    rw [edgeSet_edge]
    exact Set.sdiff_subset
  set S := (finite_spanForest hG).toFinset with hS
  set S' := (finite_spanForest hG').toFinset with hS'
  have hcS : tau G = S.card := Set.ncard_eq_toFinset_card _ _
  have hcS' : tau (G ⊔ edge x y) = S'.card := Set.ncard_eq_toFinset_card _ _
  let g : ℕ → SimpleGraph V → SimpleGraph V := fun i T =>
    T.deleteEdges {s(p.getVert i, p.getVert (i + 1))} ⊔ edge x y
  have hsub : S' ⊆ S ∪ (Finset.range p.length).biUnion fun i => S.image (g i) := by
    intro T hT
    rw [hS', Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hT
    rw [Finset.mem_union]
    by_cases hxy : T.Adj x y
    · right
      set T0 := T.deleteEdges {s(x, y)} with hT0
      have hTT : T0 ⊔ edge x y = T := deleteEdge_sup_edge hxy
      have hnr : ¬ T0.Reachable x y := IsSpanForest.not_reachable_delete hT.acyclic hxy
      -- the walk leaves the component of `x` at some edge
      have hex : ∃ i, ¬ T0.Reachable x (p.getVert i) := ⟨p.length, by rwa [p.getVert_length]⟩
      obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := by
        refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
        have := Nat.find_spec hex
        rw [h0, p.getVert_zero] at this
        exact this (Reachable.refl _)
      have hb : ¬ T0.Reachable x (p.getVert (i + 1)) := hi ▸ Nat.find_spec hex
      have ha : T0.Reachable x (p.getVert i) := not_not.mp (Nat.find_min hex (by lia))
      have hil : i < p.length := by
        have : Nat.find hex ≤ p.length := Nat.find_min' hex (by rwa [p.getVert_length])
        lia
      have hab : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ hil
      have hnab : ¬ T0.Reachable (p.getVert i) (p.getVert (i + 1)) := fun h => hb (ha.trans h)
      rw [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_range.mpr hil, Finset.mem_image.mpr
        ⟨T0 ⊔ edge (p.getVert i) (p.getVert (i + 1)), ?_, ?_⟩⟩
      · rw [hS, Set.Finite.mem_toFinset]
        have hT0G : T0 ≤ G := by
          intro u v huv
          rw [hT0, deleteEdges_adj] at huv
          rcases (sup_adj _ _ _ _).mp (hT.le huv.1) with h | h
          · exact h
          · rw [edge_adj] at h
            exact absurd (by
              rw [Set.mem_singleton_iff, Sym2.eq_iff]; exact h.1) huv.2
        refine ⟨sup_le hT0G ?_, ?_, ?_⟩
        · rw [edge_le_iff]; exact Or.inr hab
        · exact IsAcyclic.sup_edge_of_not_reachable hnab (hT.acyclic.anti (deleteEdges_le _))
        · have hby : T0.Reachable y (p.getVert (i + 1)) := by
            have h1 : T.Reachable x (p.getVert (i + 1)) :=
              hT.reachable ((p.take (i + 1)).reachable.mono le_sup_left)
            rw [← hTT] at h1
            exact (reachable_sup_edge h1).resolve_left hb
          have hadj : (T0 ⊔ edge (p.getVert i) (p.getVert (i + 1))).Reachable x y := by
            refine (ha.mono le_sup_left).trans (Reachable.trans ?_ (hby.symm.mono le_sup_left))
            refine Adj.reachable ?_
            rw [sup_adj, edge_adj]
            exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hab.ne⟩
          intro u v huv
          have h1 : T.Reachable u v := hT.reach u v (le_sup_left (a := G) huv)
          refine reachable_mono_of_adj (fun u v h => ?_) h1
          rw [← hTT, sup_adj, edge_adj] at h
          rcases h with h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
          · exact (h.reachable).mono le_sup_left
          · exact hadj
          · exact hadj.symm
      · show (T0 ⊔ edge _ _).deleteEdges _ ⊔ edge x y = T
        rw [sup_edge_deleteEdge fun h => hnab h.reachable, hTT]
    · left
      rw [hS, Set.Finite.mem_toFinset]
      refine ⟨fun u v huv => ?_, hT.acyclic, fun u v huv => hT.reach u v (le_sup_left (a := G) huv)⟩
      rcases (sup_adj _ _ _ _).mp (hT.le huv) with h | h
      · exact h
      · rw [edge_adj] at h
        rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd huv hxy
        · exact absurd huv.symm hxy
  rw [hcS, hcS']
  calc S'.card ≤ _ := Finset.card_le_card hsub
    _ ≤ S.card + ((Finset.range p.length).biUnion fun i => S.image (g i)).card :=
        Finset.card_union_le _ _
    _ ≤ S.card + ∑ i ∈ Finset.range p.length, S.card := by
        gcongr
        exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => Finset.card_image_le)
    _ = (1 + p.length) * S.card := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

/-- (13.1), first case: an edge between two components does not change `tau`. -/
theorem tau_sup_edge_of_not_reachable {G : SimpleGraph V} {x y : V} (h : ¬ G.Reachable x y) :
    tau (G ⊔ edge x y) = tau G := by
  have hne : x ≠ y := fun hxy => h (hxy ▸ Reachable.refl _)
  have hadj : (G ⊔ edge x y).Adj x y := by
    rw [sup_adj, edge_adj]; exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
  symm
  refine Set.ncard_congr (fun T _ => T ⊔ edge x y) ?_ ?_ ?_
  · intro T hT
    have hnr : ¬ T.Reachable x y := fun hr => h (hr.mono hT.le)
    refine ⟨sup_le_sup_right hT.le _, hT.acyclic.sup_edge_of_not_reachable hnr, ?_⟩
    intro u v huv
    rcases (sup_adj _ _ _ _).mp huv with h | h
    · exact (hT.reach u v h).mono le_sup_left
    · exact ((le_sup_right : edge x y ≤ T ⊔ edge x y) h).reachable
  · intro T T' hT hT' hE
    have h1 : ¬ T.Adj x y := fun hr => h (hr.reachable.mono hT.le)
    have h2 : ¬ T'.Adj x y := fun hr => h (hr.reachable.mono hT'.le)
    rw [← sup_edge_deleteEdge h1, ← sup_edge_deleteEdge h2]
    exact congrArg (fun G : SimpleGraph V => G.deleteEdges {s(x, y)}) hE
  · intro T hT
    -- every spanning forest contains the edge
    have hG0 : ¬ G.Adj x y := fun h' => h h'.reachable
    have hTxy : T.Adj x y := by
      by_contra hn
      have hle : T ≤ G := by
        intro u v huv
        rcases (sup_adj _ _ _ _).mp (hT.le huv) with h | h
        · exact h
        · rw [edge_adj] at h
          rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd huv hn
          · exact absurd huv.symm hn
      exact h ((hT.reach x y hadj).mono hle)
    refine ⟨T.deleteEdges {s(x, y)}, ⟨?_, hT.acyclic.anti (deleteEdges_le _), ?_⟩,
      deleteEdge_sup_edge hTxy⟩
    · rw [← sup_edge_deleteEdge hG0]
      exact deleteEdges_mono hT.le
    · intro u v huv
      have h0le : T.deleteEdges {s(x, y)} ≤ G := by
        rw [← sup_edge_deleteEdge hG0]; exact deleteEdges_mono hT.le
      have h1 : T.Reachable u v := hT.reach u v (le_sup_left (a := G) huv)
      by_contra hn
      -- otherwise `u`, `v` are on different sides of the edge `xy`
      have key : ∀ a b, G.Reachable a b → T.Reachable a b →
          (T.deleteEdges {s(x, y)}).Reachable a b := by
        intro a b hab hTab
        obtain ⟨p, hp⟩ := hTab.exists_isPath
        by_cases hmem : s(x, y) ∈ p.edges
        · exfalso
          -- split the path at the edge
          have h2 : (T.deleteEdges {s(x, y)}).Reachable a x ∧
                (T.deleteEdges {s(x, y)}).Reachable y b ∨
              (T.deleteEdges {s(x, y)}).Reachable a y ∧
                (T.deleteEdges {s(x, y)}).Reachable x b := by
            clear hn hab hTab
            induction p with
            | nil => simp at hmem
            | @cons a c b hac q ih =>
              rw [Walk.cons_isPath_iff] at hp
              rw [Walk.edges_cons, List.mem_cons] at hmem
              rcases hmem with hmem | hmem
              · have hq : s(x, y) ∉ q.edges := fun hq => hp.2 (by
                  rw [Sym2.eq_iff] at hmem
                  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact q.fst_mem_support_of_mem_edges hq
                  · exact q.snd_mem_support_of_mem_edges hq)
                have hr : (T.deleteEdges {s(x, y)}).Reachable c b :=
                  ⟨q.toDeleteEdges _ fun e he hc => hq (by
                    rw [Set.mem_singleton_iff] at hc; rwa [← hc])⟩
                rw [Sym2.eq_iff] at hmem
                rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inl ⟨Reachable.refl _, hr⟩
                · exact Or.inr ⟨Reachable.refl _, hr⟩
              · have hne' : s(a, c) ≠ s(x, y) := fun he => hp.2 (by
                  rw [← he] at hmem; exact q.fst_mem_support_of_mem_edges hmem)
                have hr : (T.deleteEdges {s(x, y)}).Reachable a c := Adj.reachable (by
                  rw [deleteEdges_adj]; exact ⟨hac, hne'⟩)
                rcases ih hp.1 hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨hr.trans h1, h2⟩
                · exact Or.inr ⟨hr.trans h1, h2⟩
          rcases h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h ((h1.mono h0le).symm.trans (hab.trans (h2.mono h0le).symm))
          · exact h ((h2.mono h0le).trans (hab.symm.trans (h1.mono h0le)))
        · exact ⟨p.toDeleteEdges _ fun e he hc => hmem (by
            rw [Set.mem_singleton_iff] at hc; rwa [← hc])⟩
      exact hn (key u v huv.reachable h1)

/-- A subgraph with the same components has fewer spanning forests. -/
theorem tau_mono {G H : SimpleGraph V} (hH : H.edgeSet.Finite) (hle : G ≤ H)
    (h : ∀ u v, H.Adj u v → G.Reachable u v) : tau G ≤ tau H :=
  Set.ncard_le_ncard (fun _ hT => ⟨hT.le.trans hle, hT.acyclic, fun u v huv =>
    hT.reachable (h u v huv)⟩) (finite_spanForest hH)

/-- `tau` of the union of two graphs without common non-isolated vertices. -/
theorem tau_sup_le_mul {G H : SimpleGraph V} (hG : G.edgeSet.Finite) (hH : H.edgeSet.Finite)
    (hd : ∀ u v w, G.Adj u v → ¬ H.Adj u w) : tau (G ⊔ H) ≤ tau G * tau H := by
  classical
  have key : ∀ {G H T : SimpleGraph V}, (∀ u v w, G.Adj u v → ¬ H.Adj u w) →
      IsSpanForest (G ⊔ H) T → IsSpanForest G (T ⊓ G) := by
    intro G H T hd hT
    refine ⟨inf_le_right, hT.acyclic.anti inf_le_left, fun u v huv => ?_⟩
    have h1 : T.Reachable u v := hT.reach u v (le_sup_left (a := G) huv)
    rw [reachable_iff_reflTransGen] at h1
    have h2 : (T ⊓ G).Reachable u v ∧ ∃ w, G.Adj v w := by
      have hu : ∃ w, G.Adj u w := ⟨_, huv⟩
      clear huv
      induction h1 with
      | refl => exact ⟨Reachable.refl _, hu⟩
      | @tail b c _ hbc ih =>
        obtain ⟨ih1, w, hw⟩ := ih
        have hbc' : G.Adj b c :=
          ((sup_adj _ _ _ _).mp (hT.le hbc)).resolve_right (hd b w c hw)
        exact ⟨ih1.trans (Adj.reachable ⟨hbc, hbc'⟩), b, hbc'.symm⟩
    exact h2.1
  set A := (finite_spanForest hG).toFinset with hA
  set B := (finite_spanForest hH).toFinset with hB
  have hcA : tau G = A.card := Set.ncard_eq_toFinset_card _ _
  have hcB : tau H = B.card := Set.ncard_eq_toFinset_card _ _
  rw [hcA, hcB]
  refine le_trans ?_ (Finset.card_image₂_le (fun a b : SimpleGraph V => a ⊔ b) A B)
  rw [tau, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun T hT => ?_) (Finset.finite_toSet _)
  rw [Finset.mem_coe, Finset.mem_image₂]
  refine ⟨T ⊓ G, ?_, T ⊓ H, ?_, ?_⟩
  · rw [hA, Set.Finite.mem_toFinset]; exact key hd hT
  · rw [hB, Set.Finite.mem_toFinset]
    refine key (G := H) (H := G) (fun u v w h1 h2 => hd u w v h2 h1) ?_
    rw [sup_comm]; exact hT
  · rw [← inf_sup_left]; exact inf_eq_left.mpr hT.le

@[simp] lemma tau_bot : tau (⊥ : SimpleGraph V) = 1 := by
  rw [tau, Set.ncard_eq_one]
  refine ⟨⊥, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨le_rfl, isAcyclic_bot, fun _ _ h => h.elim⟩,
    fun T hT => le_bot_iff.mp hT.le⟩⟩

end LJ.Low
