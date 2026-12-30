import Orient.Thin.Expansion

/-! Adding leaves at a specified neighbour builds a spanning tree.
The tree can be oriented towards any prescribed root. -/
noncomputable section
open Finset Function LJ
open scoped Classical ENNReal
namespace Orient.Thin.Cluster

variable {ι : Type*} [DecidableEq ι] {f : ι → ι} {B : Finset ι} {a i : ι}

lemma exit_iterate (hf : Exit f B) (ha : f a = a)
    (hp : ∀ j ∈ B, f j ∈ insert a B) :
    ∀ i ∈ insert a B, f^[B.card] i = a := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl|hb
    · simp
    obtain ⟨j,hj,hl⟩ := leaf hf hb
    have hm (i) (hi : i ∈ B) : f i ∈ insert a (B.erase j) := by
      rcases mem_insert.mp (hp i hi) with e|h
      · exact mem_insert.mpr (Or.inl e)
      exact mem_insert_of_mem (mem_erase.mpr ⟨hl _ hi,h⟩)
    have h' := ih _ (erase_ssubset hj) (fun C hc => hf C (hc.trans (erase_subset _ _)))
      (fun i hi => hm i (mem_erase.mp hi).2)
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact iterate_fixed ha _
    rw [← card_erase_add_one hj,iterate_succ_apply]
    exact h' _ (hm i hi)

def bond (p : Period) (x y : Plane) := ENNReal.ofReal (K6 p x y)

lemma bond_symm (p : Period) (x y : Plane) : bond p x y = bond p y x := by
  rw [bond,bond,K6_symm]

inductive Span (p : Period) (z : ι → Plane) : Finset ι → ℝ≥0∞ → Prop
  | single (a : ι) : Span p z {a} 1
  | add {T : Finset ι} {w : ℝ≥0∞} {i j : ι} (h : Span p z T w) (hi : i ∉ T)
      (hj : j ∈ T) : Span p z (insert i T) (bond p (z i) (z j) * w)

variable {p : Period} {z : ι → Plane} {T : Finset ι} {w : ℝ≥0∞}

lemma Span.star (h : Span p z T w) (ha : a ∈ T) (hd : Disjoint B T) :
    Span p z (B ∪ T) ((∏ i ∈ B, bond p (z i) (z a)) * w) := by
  induction B using Finset.induction_on with
  | empty => simpa
  | @insert i B hi ih =>
    rw [disjoint_insert_left] at hd
    rw [insert_union,prod_insert hi,mul_assoc]
    exact (ih hd.2).add (by simp [hi,hd.1]) (mem_union_right _ ha)

lemma Span.orient (h : Span p z T w) (a : ι) (ha : a ∈ T) :
    ∃ f : ι → ι, f a = a ∧ Exit f (T.erase a) ∧ (∀ i ∈ T, f i ∈ T) ∧
      w = ∏ i ∈ T.erase a, bond p (z i) (z (f i)) := by
  induction h generalizing a with
  | single j =>
    obtain rfl := mem_singleton.mp ha
    exact ⟨id,rfl,by simp [Exit],fun _ h => h,by simp⟩
  | @add T w i j _ hi hj ih =>
    rcases mem_insert.mp ha with rfl|ha
    · obtain ⟨f,hf,he,hp,hw⟩ := ih j hj
      have hne : a ≠ j := fun e => hi (e.symm ▸ hj)
      let g := update (update f j a) a a
      have e (i) (hi' : i ∈ T) (hij : i ≠ j) : g i = f i := by
        simp [g,update_of_ne hij,update_of_ne (show i ≠ a from fun h => hi (h ▸ hi'))]
      have ej : g j = a := by simp [g,hne.symm]
      rw [erase_insert hi]
      refine ⟨g,update_self _ _ _,?_,?_,?_⟩
      · intro C hc hC
        by_cases h : j ∈ C
        · exact ⟨j,h,by rw [ej]; exact mt (@hc a) hi⟩
        obtain ⟨u,hu,hf'⟩ := he C (fun u hu => mem_erase.mpr
          ⟨fun h' => h (h' ▸ hu),hc hu⟩) hC
        exact ⟨u,hu,by rwa [e u (hc hu) (fun h' => h (h' ▸ hu))]⟩
      · intro u hu
        rcases mem_insert.mp hu with rfl|hu
        · simp [g]
        by_cases h : u = j
        · rw [h,ej]; exact mem_insert_self _ _
        rw [e _ hu h]; exact mem_insert_of_mem (hp _ hu)
      · rw [← mul_prod_erase _ _ hj,ej,bond_symm p (z a),hw]
        exact congrArg _ (prod_congr rfl fun u hu => by
          rw [e u (mem_erase.mp hu).2 (mem_erase.mp hu).1])
    · obtain ⟨f,hf,he,hp,hw⟩ := ih a ha
      have hne : i ≠ a := fun e => hi (e.symm ▸ ha)
      let g := update f i j
      have e (u) (hu : u ∈ T) : g u = f u :=
        update_of_ne (show u ≠ i from fun h => hi (h ▸ hu)) _ _
      rw [erase_insert_of_ne hne]
      refine ⟨g,(e a ha).trans hf,?_,?_,?_⟩
      · intro C hc hC
        rcases (C.erase i).eq_empty_or_nonempty with h|h
        · obtain ⟨u,hu⟩ := hC
          have he' (v) (hv : v ∈ C) : v = i := by
            by_contra hn
            exact notMem_empty v (h ▸ mem_erase.mpr ⟨hn,hv⟩)
          refine ⟨u,hu,fun h' => ?_⟩
          have := he' _ h'
          rw [he' u hu,show g i = j from update_self _ _ _] at this
          exact hi (this ▸ hj)
        have hs : C.erase i ⊆ T.erase a := fun _ hu =>
          (mem_insert.mp (hc (mem_erase.mp hu).2)).resolve_left (mem_erase.mp hu).1
        obtain ⟨u,hu,hn⟩ := he _ hs h
        have hut := (mem_erase.mp (hs hu)).2
        refine ⟨u,(mem_erase.mp hu).2,?_⟩
        rw [e _ hut]
        exact fun hu' => hn (mem_erase.mpr ⟨fun h' => hi (h' ▸ hp u hut),hu'⟩)
      · intro u hu
        rcases mem_insert.mp hu with rfl|hu
        · simp [g,hj]
        rw [e u hu]; exact mem_insert_of_mem (hp u hu)
      · rw [prod_insert (by simp [hi]),show g i = j from update_self _ _ _,hw]
        exact congrArg _ (prod_congr rfl fun u hu => by rw [e _ (mem_erase.mp hu).2])

lemma Span.tree_le {k r : ℕ} {x : Args k} {o : Fin r → Op k} (hr : 0 < r)
    (h : Span p (fun i => x (o i).1) univ w) :
    w ≤ ENNReal.ofReal (tree (some p) x o) := by
  let a : Fin r := ⟨0,hr⟩
  obtain ⟨f,hf,he,hp,hw⟩ := h.orient a (mem_univ _)
  have h1 (i : Fin r) : i.val = 0 ↔ i = a := ⟨fun e => Fin.ext e,by rintro rfl; rfl⟩
  have hit (i : Fin r) : f^[r] i = a := by
    have hi : a ∈ (univ : Finset (Fin r)) := mem_univ a
    have h' := exit_iterate he hf (by rw [insert_erase hi]; exact fun _ _ => mem_univ _)
    rw [insert_erase hi] at h'
    have hc := card_erase_add_one hi
    rw [card_univ,Fintype.card_fin] at hc
    have h'' : f^[(univ.erase a).card+1] i = a := by
      rw [iterate_succ_apply',h' _ (mem_univ _),hf]
    rwa [hc] at h''
  have h2 : ∀ i, (i.val = 0 → f i = i) ∧ (f^[r] i).val = 0 :=
    fun i => ⟨fun hi => by rw [(h1 _).mp hi,hf],by rw [hit]⟩
  unfold tree
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (single_le_sum ?_ (mem_univ f)))
  · rw [ite_eq_left h2,hw]
    rw [← mul_prod_erase _ _ (mem_univ a),ite_eq_left (show a.val = 0 from rfl),one_mul,
      prod_ite_of_false (fun i hi he => (mem_erase.mp hi).1 ((h1 _).mp he))]
    exact le_of_eq (ENNReal.ofReal_prod_of_nonneg (fun i _ => (K6_pos _ _ _).le)).symm
  intro g _
  split
  · refine prod_nonneg fun i _ => ?_
    split
    · exact zero_le_one
    exact (K6_pos _ _ _).le
  exact le_rfl

end Orient.Thin.Cluster
