import LJLow.Diag
import LJLow.Forest
import LJLow.Sites

/-!
# Lemma 13.2: gluing

Let `D` be connected with a `*`-connected complement, `C₀ ⊆ D` and `K ⊆ Dᶜ` finite sets which contain
all sites of `D`, resp. `Dᶜ`, which are `*`-adjacent to the other set.  Then
`tau (C₀ ∪ K) ≤ 4 ^ (b - 1) * tau C₀ * tau K` with `b = b(D)`.  In the paper `K` is the union of the
connected sets `C_P`; since `tau` of a graph is the product over the components, the connectedness of
`C₀` and of the `C_P` is not needed here.
-/

namespace LJ.Low

open SimpleGraph

lemma gr_edgeSet_finite {A : Set Site} (hA : A.Finite) : (gr A).edgeSet.Finite := by
  refine ((hA.prod hA).image fun p : Site × Site => s(p.1, p.2)).subset ?_
  intro e he
  induction e using Sym2.ind with
  | _ x y => exact ⟨(x, y), ⟨he.1, he.2.1⟩, rfl⟩

lemma IsDiag.not_nbr {D : Set Site} {u v : Site} (h : IsDiag D u v) : ¬ Nbr u v := by
  obtain ⟨d, hd, rfl, _⟩ := h
  rcases hd with rfl | rfl | rfl | rfl <;> simp [Nbr, rot]

lemma IsDiag.ne {D : Set Site} {u v : Site} (h : IsDiag D u v) : u ≠ v := by
  obtain ⟨d, hd, rfl, _⟩ := h
  rcases hd with rfl | rfl | rfl | rfl <;> simp [rot, Prod.ext_iff]

/-- The graph of the diagonals of Lemma 12.1 (c). -/
def diagG (D : Set Site) : SimpleGraph Site :=
  ⟨IsDiag D, ⟨fun _ _ h => h.symm⟩, ⟨fun _ h => h.ne rfl⟩⟩

lemma diagG_finite {D : Set Site} (h : (bondsOf D).Finite) : (diagG D).edgeSet.Finite := by
  refine (h.image fun e : Site × Site => s(e.1 + e.2, e.1 + e.2 + -e.2 + rot (-e.2))).subset ?_
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    have he' : IsDiag D x y := he
    obtain ⟨d, hd, rfl, h1, h2, h3, h4⟩ := he'
    refine ⟨(x + d, -d), ⟨hd.neg, h3, ?_⟩, ?_⟩
    · show x + d + -d ∉ D
      rwa [add_neg_cancel_right]
    · simp only [add_neg_cancel_right, neg_neg]

/-- The diagonals do not change `tau`. -/
lemma tau_sup_diag {D K : Set Site} (hD : PConn D) (hK : K ⊆ Dᶜ) (F : Finset (Sym2 Site))
    (hF : ∀ e ∈ F, e ∈ (diagG D).edgeSet) :
    tau (gr K ⊔ fromEdgeSet (F : Set (Sym2 Site))) = tau (gr K) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert e F he ih =>
    induction e using Sym2.ind with
    | _ y y' =>
      have hyy : IsDiag D y y' := hF _ (Finset.mem_insert_self _ _)
      rw [Finset.coe_insert, Set.insert_eq, Set.union_comm, fromEdgeSet_union, ← sup_assoc]
      have h1 := diag_not_reachable hD hyy (K := gr K ⊔ fromEdgeSet (F : Set (Sym2 Site))) (by
        intro u v huv
        rcases (sup_adj _ _ _ _).mp huv with huv | huv
        · refine ⟨hK huv.1, hK huv.2.1, Or.inl huv.2.2, fun h => hyy.not_nbr ?_⟩
          rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv.2.2
          · exact huv.2.2.symm
        · rw [fromEdgeSet_adj] at huv
          have h2 : IsDiag D u v := hF _ (Finset.mem_insert_of_mem huv.1)
          refine ⟨?_, ?_, Or.inr h2, fun h => he (h ▸ huv.1)⟩
          · obtain ⟨_, _, _, h, _⟩ := h2; exact h
          · obtain ⟨_, _, _, _, h, _⟩ := h2; exact h)
      exact (tau_sup_edge_of_not_reachable h1).trans
        (ih fun e he => hF e (Finset.mem_insert_of_mem he))

/-- Consecutive boundary bonds are joined by a path of length at most `3`. -/
lemma step_walk {D C₀ K : Set Site} {G : SimpleGraph Site} (h₀ : outer D ⊆ C₀)
    (hK : outer Dᶜ ⊆ K) (h1 : gr C₀ ≤ G) (h2 : gr K ≤ G) (h3 : diagG D ≤ G) {e : Site × Site}
    (he : e ∈ bondsOf D) (hadj : G.Adj e.1 (e.1 + e.2)) :
    ∃ p : G.Walk (succB D e).1 ((succB D e).1 + (succB D e).2), p.length ≤ 3 := by
  obtain ⟨x, d⟩ := e
  obtain ⟨hd, hx, hy⟩ := he
  simp only at hd hx hy hadj
  have hxo : x ∈ outer D := ⟨hx, _, hy, (hd.nbr x).star⟩
  have hyo : x + d ∈ outer Dᶜ := ⟨hy, x, fun h => h hx, (hd.nbr x).symm.star⟩
  rcases succB_cases D x d with ⟨h, h4⟩ | ⟨h, h', h4⟩ | ⟨h, h', h4⟩ <;> rw [h4]
  · show ∃ p : G.Walk x (x + rot d), p.length ≤ 3
    have hzo : x + rot d ∈ outer Dᶜ := ⟨h, x, fun h => h hx, (hd.rot.nbr x).symm.star⟩
    by_cases hf : x + d + rot d ∈ D
    · -- the diagonal
      have hdg : IsDiag D (x + d) (x + rot d) := by
        refine ⟨rot d, hd.rot, ?_, hy, h, hf, ?_⟩
        · rw [rot_rot]; abel
        · rwa [rot_rot, add_neg_cancel_right]
      exact ⟨.cons hadj (.cons (h3 hdg) .nil), by simp⟩
    · have hfo : x + d + rot d ∈ outer Dᶜ := by
        refine ⟨hf, x, fun h => h hx, (star_diag hd x).symm⟩
      have e1 : (gr K).Adj (x + d) (x + d + rot d) := ⟨hK hyo, hK hfo, hd.rot.nbr _⟩
      have e2 : (gr K).Adj (x + d + rot d) (x + rot d) := by
        refine ⟨hK hfo, hK hzo, ?_⟩
        rw [add_right_comm]; exact (hd.nbr _).symm
      exact ⟨.cons hadj (.cons (h2 e1) (.cons (h2 e2) .nil)), by simp⟩
  · show ∃ p : G.Walk (x + rot d) (x + rot d + d), p.length ≤ 3
    rw [add_right_comm] at h'
    have hzo : x + rot d ∈ outer D := ⟨h, _, h', (hd.nbr _).star⟩
    have hfo : x + rot d + d ∈ outer Dᶜ := ⟨h', _, fun h1 => h1 h, (hd.nbr _).symm.star⟩
    have e1 : (gr C₀).Adj (x + rot d) x := ⟨h₀ hzo, h₀ hxo, (hd.rot.nbr x).symm⟩
    have e2 : (gr K).Adj (x + d) (x + rot d + d) := by
      refine ⟨hK hyo, hK hfo, ?_⟩
      rw [add_right_comm]; exact hd.rot.nbr _
    exact ⟨.cons (h1 e1) (.cons hadj (.cons (h2 e2) .nil)), by simp⟩
  · show ∃ p : G.Walk (x + d + rot d) (x + d + rot d + -rot d), p.length ≤ 3
    rw [add_neg_cancel_right]
    have hzo : x + rot d ∈ outer D := by
      refine ⟨h, x + d, hy, ?_⟩
      have := star_diag hd.rot.neg (x + rot d)
      rw [rot_neg, rot_rot, neg_neg, add_neg_cancel_right] at this
      exact this
    have hfo : x + d + rot d ∈ outer D := ⟨h', x + d, hy, (hd.rot.nbr _).symm.star⟩
    have e1 : (gr C₀).Adj (x + d + rot d) (x + rot d) := by
      refine ⟨h₀ hfo, h₀ hzo, ?_⟩
      rw [add_right_comm]; exact (hd.nbr _).symm
    have e2 : (gr C₀).Adj (x + rot d) x := ⟨h₀ hzo, h₀ hxo, (hd.rot.nbr x).symm⟩
    exact ⟨.cons (h1 e1) (.cons (h1 e2) (.cons hadj .nil)), by simp⟩

/-- The graphs in the proof of Lemma 13.2. -/
noncomputable def glueSeq (D : Set Site) (G₀ : SimpleGraph Site) (e : Site × Site) :
    ℕ → SimpleGraph Site
  | 0 => G₀ ⊔ edge e.1 (e.1 + e.2)
  | k + 1 => glueSeq D G₀ e k ⊔
      edge ((succB D)^[k + 1] e).1 (((succB D)^[k + 1] e).1 + ((succB D)^[k + 1] e).2)

lemma iterate_mem {D : Set Site} {e : Site × Site} (he : e ∈ bondsOf D) (k : ℕ) :
    (succB D)^[k] e ∈ bondsOf D := by
  induction k with
  | zero => exact he
  | succ k ih => rw [Function.iterate_succ_apply']; exact succB_mem ih

lemma bond_ne {D : Set Site} {e : Site × Site} (he : e ∈ bondsOf D) : e.1 ≠ e.1 + e.2 :=
  fun h => he.2.2 (h ▸ he.2.1)

lemma edge_adj_self {x y : Site} (h : x ≠ y) : (edge x y).Adj x y := by
  rw [edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, h⟩

lemma edge_finite (x y : Site) : (edge x y).edgeSet.Finite :=
  (Set.finite_singleton s(x, y)).subset (by rw [edgeSet_edge]; exact Set.sdiff_subset)

lemma glueSeq_finite {D : Set Site} {G₀ : SimpleGraph Site} (e : Site × Site)
    (h : G₀.edgeSet.Finite) (k : ℕ) : (glueSeq D G₀ e k).edgeSet.Finite := by
  induction k with
  | zero => rw [glueSeq, edgeSet_sup]; exact h.union (edge_finite _ _)
  | succ k ih => rw [glueSeq, edgeSet_sup]; exact ih.union (edge_finite _ _)

lemma glueSeq_adj {D : Set Site} {G₀ : SimpleGraph Site} {e : Site × Site} (he : e ∈ bondsOf D)
    {j k : ℕ} (hjk : j ≤ k) : (glueSeq D G₀ e k).Adj ((succB D)^[j] e).1
      (((succB D)^[j] e).1 + ((succB D)^[j] e).2) := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact Or.inr (edge_adj_self (bond_ne he))
  | succ k ih =>
    rcases Nat.lt_or_ge k j with h | h
    · obtain rfl : j = k + 1 := by omega
      exact Or.inr (edge_adj_self (bond_ne (iterate_mem he _)))
    · exact Or.inl (ih h)

lemma glueSeq_le {D : Set Site} {G₀ : SimpleGraph Site} (e : Site × Site) (k : ℕ) :
    G₀ ≤ glueSeq D G₀ e k := by
  induction k with
  | zero => exact le_sup_left
  | succ k ih => exact ih.trans le_sup_left

lemma glueSeq_cases {D : Set Site} {G₀ : SimpleGraph Site} {e : Site × Site} (he : e ∈ bondsOf D)
    (k : ℕ) {u v : Site} (h : (glueSeq D G₀ e k).Adj u v) :
    G₀.Adj u v ∨ ∃ f ∈ bondsOf D, (u = f.1 ∧ v = f.1 + f.2) ∨ (u = f.1 + f.2 ∧ v = f.1) := by
  induction k with
  | zero =>
    rcases h with h | h
    · exact Or.inl h
    · rw [edge_adj] at h
      exact Or.inr ⟨e, he, h.1⟩
  | succ k ih =>
    rcases h with h | h
    · exact ih h
    · rw [edge_adj] at h
      exact Or.inr ⟨_, iterate_mem he (k + 1), h.1⟩

/-- Lemma 13.2. -/
theorem tau_glue {D C₀ K : Set Site} (hD : PConn D) (hH : SConn Dᶜ) (hne : (bondsOf D).Nonempty)
    (hC₀ : C₀ ⊆ D) (hK : K ⊆ Dᶜ) (hC₀f : C₀.Finite) (hKf : K.Finite) (ho : outer D ⊆ C₀)
    (hoK : outer Dᶜ ⊆ K) :
    tau (gr (C₀ ∪ K)) ≤ 4 ^ (bd D - 1) * (tau (gr C₀) * tau (gr K)) := by
  classical
  obtain ⟨e, he⟩ := hne
  have hfin : (bondsOf D).Finite := by
    refine (hC₀f.prod dirs.finite_toSet).subset fun f hf => ⟨ho ?_, mem_dirs.mpr hf.1⟩
    exact ⟨hf.2.1, _, hf.2.2, (hf.1.nbr _).star⟩
  have hdf := diagG_finite hfin
  set G₀ := gr C₀ ⊔ (gr K ⊔ diagG D) with hG₀
  have hGKf : (gr K ⊔ diagG D).edgeSet.Finite := by
    rw [edgeSet_sup]; exact (gr_edgeSet_finite hKf).union hdf
  have hG₀f : G₀.edgeSet.Finite := by
    rw [hG₀, edgeSet_sup]; exact (gr_edgeSet_finite hC₀f).union hGKf
  have h1 : tau (gr K ⊔ diagG D) = tau (gr K) := by
    have := tau_sup_diag hD hK hdf.toFinset fun e he => by rwa [Set.Finite.mem_toFinset] at he
    rwa [Set.Finite.coe_toFinset, fromEdgeSet_edgeSet] at this
  have hside : ∀ u v, G₀.Adj u v → (u ∈ D ↔ v ∈ D) := by
    rintro u v (h | h | h)
    · exact ⟨fun _ => hC₀ h.2.1, fun _ => hC₀ h.1⟩
    · exact ⟨fun hu => (hK h.1 hu).elim, fun hv => (hK h.2.1 hv).elim⟩
    · obtain ⟨_, _, _, h3, h4, _⟩ := h
      exact ⟨fun hu => (h3 hu).elim, fun hv => (h4 hv).elim⟩
  have h2 : tau G₀ ≤ tau (gr C₀) * tau (gr K) := by
    rw [← h1]
    refine tau_sup_le_mul (gr_edgeSet_finite hC₀f) hGKf fun u v w h3 h4 => ?_
    rcases h4 with h4 | h4
    · exact hK h4.1 (hC₀ h3.1)
    · obtain ⟨_, _, _, h5, _⟩ := h4
      exact h5 (hC₀ h3.1)
  have h3 : tau (glueSeq D G₀ e 0) = tau G₀ := by
    refine tau_sup_edge_of_not_reachable fun hr => he.2.2 ?_
    have key : ∀ v, G₀.Reachable e.1 v → v ∈ D := by
      intro v hv
      rw [reachable_iff_reflTransGen] at hv
      induction hv with
      | refl => exact he.2.1
      | tail _ hbc ih => exact (hside _ _ hbc).mp ih
    exact key _ hr
  have h4 : ∀ k, tau (glueSeq D G₀ e k) ≤ 4 ^ k * tau G₀ := by
    intro k
    induction k with
    | zero => rw [h3, pow_zero, one_mul]
    | succ k ih =>
      have hle := glueSeq_le (D := D) (G₀ := G₀) e k
      have h6 := step_walk ho hoK (le_sup_left.trans hle)
        ((le_sup_left.trans le_sup_right).trans hle) ((le_sup_right.trans le_sup_right).trans hle)
        (iterate_mem he k) (glueSeq_adj he le_rfl)
      rw [← Function.iterate_succ_apply' (succB D) k e] at h6
      obtain ⟨p, hp⟩ := h6
      have h5 := tau_sup_edge_le (glueSeq_finite e hG₀f k) p
      calc _ ≤ _ := h5
        _ ≤ 4 * (4 ^ k * tau G₀) := Nat.mul_le_mul (by omega) ih
        _ = _ := by ring
  have hb : 0 < bd D := (Set.ncard_pos hfin).mpr ⟨e, he⟩
  have h5 : gr (C₀ ∪ K) ≤ glueSeq D G₀ e (bd D - 1) := by
    have hbond : ∀ u v, Nbr u v → u ∈ D → v ∉ D → (glueSeq D G₀ e (bd D - 1)).Adj u v := by
      intro u v huv hu hv
      obtain ⟨d, hd, rfl⟩ := nbr_iff_dir.mp huv
      obtain ⟨k, hk, hk'⟩ := bonds_cycle hD hH hfin he (u, d) ⟨hd, hu, hv⟩
      have := glueSeq_adj (G₀ := G₀) he (j := k) (k := bd D - 1) (by
        have : k < bd D := hk
        omega)
      rwa [hk'] at this
    intro u v huv
    rcases huv.1 with hu | hu <;> rcases huv.2.1 with hv | hv
    · exact glueSeq_le _ _ (Or.inl ⟨hu, hv, huv.2.2⟩)
    · exact hbond u v huv.2.2 (hC₀ hu) (hK hv)
    · exact (hbond v u huv.2.2.symm (hC₀ hv) (hK hu)).symm
    · exact glueSeq_le _ _ (Or.inr (Or.inl ⟨hu, hv, huv.2.2⟩))
  have h6 : tau (gr (C₀ ∪ K)) ≤ tau (glueSeq D G₀ e (bd D - 1)) := by
    refine tau_mono (glueSeq_finite e hG₀f _) h5 ?_
    intro u v huv
    rcases glueSeq_cases he _ huv with (h | h | h) | ⟨f, hf, h⟩
    · exact Adj.reachable (G := gr (C₀ ∪ K)) ⟨Or.inl h.1, Or.inl h.2.1, h.2.2⟩
    · exact Adj.reachable (G := gr (C₀ ∪ K)) ⟨Or.inr h.1, Or.inr h.2.1, h.2.2⟩
    · obtain ⟨d, hd, rfl, h3, h4, h5, h6⟩ := h
      have a1 : u ∈ K := hoK ⟨h3, u + d, fun h => h h5, (hd.nbr u).star⟩
      have a2 : u + d ∈ C₀ := ho ⟨h5, u, h3, (hd.nbr u).symm.star⟩
      have a3 : u + d + rot d ∈ K := hoK ⟨h4, u + d, fun h => h h5, (hd.rot.nbr _).symm.star⟩
      exact (Adj.reachable (G := gr (C₀ ∪ K)) ⟨Or.inr a1, Or.inl a2, hd.nbr u⟩).trans
        (Adj.reachable (G := gr (C₀ ∪ K)) ⟨Or.inl a2, Or.inr a3, hd.rot.nbr _⟩)
    · have a1 : f.1 ∈ C₀ := ho ⟨hf.2.1, _, hf.2.2, (hf.1.nbr _).star⟩
      have a2 : f.1 + f.2 ∈ K := hoK ⟨hf.2.2, f.1, fun h => h hf.2.1, (hf.1.nbr _).symm.star⟩
      have a3 : (gr (C₀ ∪ K)).Reachable f.1 (f.1 + f.2) :=
        Adj.reachable (G := gr (C₀ ∪ K)) ⟨Or.inl a1, Or.inr a2, hf.1.nbr _⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact a3
      · exact a3.symm
  calc _ ≤ _ := h6
    _ ≤ _ := h4 _
    _ ≤ _ := Nat.mul_le_mul_left _ h2

/-! ### Change of the vertex type -/

/-- `tau` does not see isolated vertices. -/
theorem tau_comap {V W : Type*} (f : V ↪ W) {G : SimpleGraph W}
    (h : ∀ u v, G.Adj u v → u ∈ Set.range f) : tau (G.comap f) = tau G := by
  have hmap : ∀ {S : SimpleGraph W}, S ≤ G → (S.comap f).map f = S := by
    intro S hS
    refine le_antisymm (map_comap_le f S) fun u v huv => ?_
    obtain ⟨a, rfl⟩ := h _ _ (hS huv)
    obtain ⟨b, rfl⟩ := h _ _ (hS huv).symm
    rw [map_adj]
    exact ⟨a, b, huv, rfl, rfl⟩
  have hreach : ∀ {S : SimpleGraph W}, S ≤ G → ∀ {a b}, S.Reachable (f a) (f b) →
      (S.comap f).Reachable a b := by
    intro S hS a b hab
    have key : ∀ w, S.Reachable (f a) w → ∃ c, w = f c ∧ (S.comap f).Reachable a c := by
      intro w hw
      rw [reachable_iff_reflTransGen] at hw
      induction hw with
      | refl => exact ⟨a, rfl, Reachable.refl _⟩
      | tail _ hbc ih =>
        obtain ⟨c, rfl, hc⟩ := ih
        obtain ⟨c', rfl⟩ := h _ _ (hS hbc).symm
        exact ⟨c', rfl, hc.trans (Adj.reachable hbc)⟩
    obtain ⟨c, hc, hac⟩ := key _ hab
    rwa [f.injective hc]
  refine Set.ncard_congr (fun T _ => T.map f) ?_ ?_ ?_
  · intro T hT
    refine ⟨map_le_iff_le_comap.mpr hT.le, ?_, ?_⟩
    · have hle : T.map f ≤ G := map_le_iff_le_comap.mpr hT.le
      -- a cycle in the image comes from a cycle in `T`
      rw [isAcyclic_iff_forall_adj_isBridge]
      intro u v huv
      rw [map_adj] at huv
      obtain ⟨a, b, hab, rfl, rfl⟩ := huv
      rw [isBridge_iff]
      intro hr
      have h1 := hreach ((deleteEdges_le _).trans hle) hr
      refine IsSpanForest.not_reachable_delete hT.acyclic hab (h1.mono ?_)
      intro x y hxy
      rw [comap_adj, deleteEdges_adj, map_adj] at hxy
      obtain ⟨⟨x', y', hxy', hx, hy⟩, h2⟩ := hxy
      rw [f.injective hx, f.injective hy] at hxy'
      rw [deleteEdges_adj]
      refine ⟨hxy', fun h3 => h2 ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at h3 ⊢
      rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · intro u v huv
      obtain ⟨a, rfl⟩ := h _ _ huv
      obtain ⟨b, rfl⟩ := h _ _ huv.symm
      exact (hT.reach a b huv).map (Embedding.map f T).toHom
  · intro T T' _ _ hE
    exact map_injective f hE
  · intro S hS
    exact ⟨S.comap f, ⟨fun a b hab => hS.le hab, hS.acyclic.of_comap f, fun a b hab =>
      hreach hS.le (hS.reach _ _ hab)⟩, hmap hS.le⟩

end LJ.Low
