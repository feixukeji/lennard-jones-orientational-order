import Orient.Thin.Convolution

/-! Orient a forest from the free vertices `B` to the roots `A`.
Removing a root and promoting its children gives the recursion used
by the correlation estimate. -/
noncomputable section
open Finset
open scoped Classical
namespace Orient.Thin.Cluster

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B D : Finset ι}
  {a : ι} {K : ι → ι → ℝ} {f : ι → ι}

structure Forest (A B : Finset ι) (f : ι → ι) : Prop where
  fixed : ∀ i, i ∉ B → f i = i
  parent : ∀ i ∈ B, f i ∈ A ∪ B
  exits : ∀ C ⊆ B, C.Nonempty → ∃ i ∈ C, f i ∉ C

def forests (A B : Finset ι) := univ.filter (Forest A B)

def forestSum (K : ι → ι → ℝ) (A B : Finset ι) :=
  ∑ f ∈ forests A B, ∏ i ∈ B, K i (f i)

lemma mem_forests : f ∈ forests A B ↔ Forest A B f := by simp [forests]

lemma forest_empty (K : ι → ι → ℝ) (A : Finset ι) : forestSum K A ∅ = 1 := by
  have e : forests A ∅ = {id} := by
    ext f
    rw [mem_forests,mem_singleton]
    refine ⟨fun h => funext fun i => h.fixed i (notMem_empty _),?_⟩
    rintro rfl
    exact ⟨fun _ _ => rfl,by simp,fun _ h he => (he.ne_empty (subset_empty.mp h)).elim⟩
  simp [forestSum,e]

lemma forest_no_root (K : ι → ι → ℝ) (B : Finset ι) :
    forestSum K ∅ B = unitSeq B := by
  rcases B.eq_empty_or_nonempty with rfl|hb
  · simp [unitSeq,forest_empty]
  rw [unitSeq,ite_eq_right hb.ne_empty]
  refine sum_eq_zero fun f hf => ?_
  obtain ⟨i,hi,he⟩ := (mem_forests.mp hf).exits B (Subset.refl _) hb
  exact (he (by simpa using (mem_forests.mp hf).parent i hi)).elim

lemma forest_nonneg (h : ∀ i j, 0 ≤ K i j) (A B : Finset ι) : 0 ≤ forestSum K A B :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => h _ _

def attach (a : ι) (D : Finset ι) (f : ι → ι) (i : ι) := if i ∈ D then a else f i

omit [Fintype ι] in
lemma attach_forest (ha : a ∈ A) (hd : D ⊆ B) (hab : Disjoint A B)
    (hf : Forest (A.erase a ∪ D) (B \ D) f) : Forest A B (attach a D f) := by
  have ha' : a ∉ B := disjoint_left.mp hab ha
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun C hc he => ?_⟩
  · rw [attach,ite_eq_right (mt (@hd i) hi)]
    exact hf.fixed _ fun h => hi (mem_sdiff.mp h).1
  · by_cases h : i ∈ D
    · rw [attach,ite_eq_left h]; exact mem_union_left _ ha
    rw [attach,ite_eq_right h]
    exact union_subset (union_subset ((erase_subset _ _).trans subset_union_left)
      (hd.trans subset_union_right)) (sdiff_subset.trans subset_union_right)
      (hf.parent i (mem_sdiff.mpr ⟨hi,h⟩))
  · by_cases h : ∃ i ∈ C, i ∈ D
    · obtain ⟨i,hi,hD⟩ := h
      exact ⟨i,hi,by rw [attach,ite_eq_left hD]; exact mt (@hc a) ha'⟩
    push Not at h
    obtain ⟨i,hi,hi'⟩ := hf.exits C (fun i hi => mem_sdiff.mpr ⟨hc hi,h i hi⟩) he
    exact ⟨i,hi,by rwa [attach,ite_eq_right (h i hi)]⟩

omit [Fintype ι] in
lemma child_iff (ha : a ∉ B) (hd : D ⊆ B) (hf : Forest (A.erase a ∪ D) (B \ D) f)
    (i : ι) : i ∈ D ↔ i ∈ B ∧ attach a D f i = a := by
  refine ⟨fun h => ⟨hd h,ite_eq_left h⟩,fun h => ?_⟩
  by_contra hn
  have h1 := hf.parent i (mem_sdiff.mpr ⟨h.1,hn⟩)
  rw [show f i = a from (ite_eq_right (t := a) hn).symm.trans h.2] at h1
  simp [ha,mt (@hd a) ha] at h1

omit [Fintype ι] in
lemma attach_inj (ha : a ∉ B) {E : Finset ι} {g : ι → ι} (hd : D ⊆ B) (he : E ⊆ B)
    (hf : Forest (A.erase a ∪ D) (B \ D) f) (hg : Forest (A.erase a ∪ E) (B \ E) g)
    (h : attach a D f = attach a E g) : D = E ∧ f = g := by
  have e : D = E := by ext i; rw [child_iff ha hd hf,child_iff ha he hg,h]
  subst E
  refine ⟨rfl,funext fun i => ?_⟩
  by_cases hi : i ∈ D
  · have hi' : i ∉ B \ D := by simp [hi]
    rw [hf.fixed _ hi',hg.fixed _ hi']
  simpa [attach,hi] using congrFun h i

theorem forest_step (h : ∀ i j, 0 ≤ K i j) (ha : a ∈ A) (hab : Disjoint A B) :
    (∑ D ∈ B.powerset, (∏ i ∈ D, K i a) * forestSum K (A.erase a ∪ D) (B \ D)) ≤
      forestSum K A B := by
  let S := B.powerset.sigma fun D => forests (A.erase a ∪ D) (B \ D)
  let F := fun t : (Σ _ : Finset ι, ι → ι) => attach a t.1 t.2
  have hs : S.image F ⊆ forests A B := by
    intro _ ht
    obtain ⟨⟨D,f⟩,hm,rfl⟩ := mem_image.mp ht
    obtain ⟨hd,hf⟩ := mem_sigma.mp hm
    exact mem_forests.mpr (attach_forest ha (mem_powerset.mp hd) hab (mem_forests.mp hf))
  have hi : Set.InjOn F S := by
    rintro ⟨D,f⟩ hD ⟨E,g⟩ hE he
    obtain ⟨hd,hf⟩ := mem_sigma.mp hD
    obtain ⟨he',hg⟩ := mem_sigma.mp hE
    obtain ⟨rfl,rfl⟩ := attach_inj (disjoint_left.mp hab ha) (mem_powerset.mp hd)
      (mem_powerset.mp he') (mem_forests.mp hf) (mem_forests.mp hg) he
    rfl
  refine le_trans (b := ∑ f ∈ S.image F, ∏ i ∈ B, K i (f i)) ?_
    (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => prod_nonneg fun _ _ => h _ _)
  rw [sum_image hi]
  simp only [forestSum,mul_sum]
  rw [sum_sigma']
  refine le_of_eq (sum_congr rfl ?_)
  rintro ⟨D,f⟩ ht
  have hd : D ⊆ B := mem_powerset.mp (mem_sigma.mp ht).1
  rw [← prod_sdiff hd,mul_comm (∏ i ∈ B \ D, _)]
  refine congrArg₂ (· * ·) (prod_congr rfl fun i hi => ?_) (prod_congr rfl fun i hi => ?_)
  · simp [F,attach,hi]
  · simp [F,attach,(mem_sdiff.mp hi).2]

end Orient.Thin.Cluster
