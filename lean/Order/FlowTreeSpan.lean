import Order.FlowTreeTerms

/-! Project a labelled tree to its set of positions. An added vertex
may already be present; such an edge can only decrease the weight.
Reinstating repeated occurrences costs one per extra edge. -/
noncomputable section
open LJ Finset
open scoped Classical ENNReal
namespace Orient.Evo.FlowTree
open Thin Thin.Cluster

inductive Grow (p : Period) (z : Plane) : Finset Plane → ℝ → Prop
  | root : Grow p z {z} 1
  | add {S : Finset Plane} {w : ℝ} {y : Plane} (h : Grow p z S w) (x : Plane)
      (hy : y ∈ S) : Grow p z (insert x S) (K6 p x y * w)

variable {p : Period} {z : Plane} {S T : Finset Plane} {u v : ℝ} {L : List Plane}

lemma Grow.mem (h : Grow p z S u) : z ∈ S := by
  induction h with
  | root => simp
  | add _ _ _ ih => exact mem_insert_of_mem ih

lemma Grow.nn (h : Grow p z S u) : 0 ≤ u := by
  induction h with
  | root => exact zero_le_one
  | add _ _ _ ih => exact mul_nonneg (K6_pos _ _ _).le ih

lemma Grow.join (h : Grow p z S u) (g : Grow p z T v) : Grow p z (S ∪ T) (u*v) := by
  induction g with
  | root => rwa [mul_one,union_comm,singleton_union,insert_eq_of_mem h.mem]
  | add _ x hy ih =>
    rw [union_insert,mul_left_comm]
    exact ih.add x (mem_union_right _ hy)

private lemma peel {n : ℕ} {a : Fin n} {f : Fin n → Fin n} {B : Finset (Fin n)}
    (p : Period) (x : Fin n → Plane) (hf : Exit f B) (ha : a ∉ B)
    (hp : ∀ i ∈ B, f i ∈ insert a B) :
    Grow p (x a) ((insert a B).image x) (∏ i ∈ B, K6 p (x i) (x (f i))) := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl|hb
    · simpa using (Grow.root (p := p) (z := x a))
    obtain ⟨i,hi,hl⟩ := leaf hf hb
    have ne : a ≠ i := fun e => ha (e.symm ▸ hi)
    have par (j) (hj : j ∈ B) : f j ∈ insert a (B.erase i) := by
      rw [← erase_insert_of_ne ne]
      exact mem_erase.mpr ⟨hl j hj,hp j hj⟩
    have step := ih _ (erase_ssubset hi)
      (fun C sub => hf C (sub.trans (erase_subset _ _))) (by simp [ha])
      (fun j hj => par j (mem_erase.mp hj).2)
    have h := step.add (x i) (mem_image_of_mem x (par i hi))
    rw [← image_insert,insert_comm,insert_erase hi] at h
    rw [← mul_prod_erase _ _ hi]
    exact h

lemma get_image (L : List Plane) : univ.image L.get = L.toFinset := by
  ext x
  simp only [mem_image,mem_univ,true_and,List.mem_toFinset,List.mem_iff_get]

lemma grow_term (p : Period) {L : List Plane} (a : Fin L.length) (ha : a.val = 0)
    {f : Fin L.length → Fin L.length} (hf : f ∈ parents L.length) :
    Grow p (L.get a) L.toFinset (term p L.get f) := by
  have h := peel p L.get (exits hf ha) (notMem_erase _ _)
    (fun i _ => by rw [insert_erase (mem_univ a)]; exact mem_univ _)
  rw [insert_erase (mem_univ a),get_image] at h
  rw [term,← mul_prod_erase _ _ (mem_univ a),(valid hf a).1 ha,self,one_mul]
  exact h

lemma grow_cons (p : Period) {z : Plane} {L : List Plane}
    {f : Fin (L.length+1) → Fin (L.length+1)} (hf : f ∈ parents (L.length+1)) :
    Grow p z (insert z L.toFinset) (term p (atIndex L z) f) := by
  have h := grow_term p (L := z::L) ⟨0,Nat.succ_pos _⟩ rfl hf
  rw [List.toFinset_cons] at h
  exact h

private lemma select_labels (h : Grow p z S u) (sub : S ⊆ L.toFinset) :
    ∃ A : Finset (Fin L.length), A.image L.get = S ∧
      ∃ w : ℝ, u ≤ w ∧ Span p L.get A (ENNReal.ofReal w) := by
  induction h with
  | root =>
    obtain ⟨i,hi⟩ := List.get_of_mem (List.mem_toFinset.mp (sub (mem_singleton_self _)))
    refine ⟨{i},by rw [image_singleton,hi],1,le_rfl,?_⟩
    rw [ENNReal.ofReal_one]
    exact Span.single i
  | @add S u y h x hy ih =>
    obtain ⟨A,hA,w,hw,span⟩ := ih ((subset_insert _ _).trans sub)
    by_cases e : x ∈ S
    · rw [insert_eq_of_mem e]
      exact ⟨A,hA,w,(mul_le_of_le_one_left h.nn (K6_le_one _ _ _)).trans hw,span⟩
    obtain ⟨i,hi⟩ := List.get_of_mem (List.mem_toFinset.mp (sub (mem_insert_self _ _)))
    obtain ⟨j,hj,ej⟩ := mem_image.mp (show y ∈ A.image L.get by rw [hA]; exact hy)
    have ne : i ∉ A := fun ha => e (by rw [← hA,← hi]; exact mem_image_of_mem _ ha)
    refine ⟨insert i A,by rw [image_insert,hi,hA],K6 p x y * w,
      mul_le_mul_of_nonneg_left hw (K6_pos _ _ _).le,?_⟩
    have h' := span.add ne hj
    rw [hi,ej,Thin.Cluster.bond,← ENNReal.ofReal_mul (K6_pos _ _ _).le] at h'
    exact h'

private lemma complete {A : Finset (Fin L.length)} (hA : A.image L.get = L.toFinset)
    {w : ℝ≥0∞} (h : Span p L.get A w) : Span p L.get univ w := by
  suffices ∀ B : Finset (Fin L.length), Span p L.get (B ∪ A) w by
    simpa only [union_eq_left.mpr (subset_univ A)] using this univ
  intro B
  induction B using Finset.induction_on with
  | empty => simpa
  | @insert i B _ ih =>
    rw [insert_union]
    by_cases hi : i ∈ B ∪ A
    · rwa [insert_eq_of_mem hi]
    have mem : L.get i ∈ A.image L.get := by rw [hA]; exact List.mem_toFinset.mpr (L.get_mem i)
    obtain ⟨j,hj,eq⟩ := mem_image.mp mem
    have step := ih.add hi (mem_union_right _ hj)
    rwa [eq,Thin.Cluster.bond,self,ENNReal.ofReal_one,one_mul] at step

lemma Grow.le_tree (h : Grow p z S u) (eq : S = L.toFinset) : u ≤ flowTree p L := by
  obtain ⟨A,hA,w,hw,span⟩ := select_labels h eq.le
  have hall := complete (hA.trans eq) span
  have hl : 0 < L.length := List.length_pos_of_mem
    (List.mem_toFinset.mp (eq ▸ h.mem : z ∈ L.toFinset))
  refine hw.trans ((ENNReal.ofReal_le_ofReal_iff (pos p L).le).mp ?_)
  exact Span.tree_le (x := L.get) (o := fun i : Fin L.length => (i,none)) hl hall

end Orient.Evo.FlowTree
