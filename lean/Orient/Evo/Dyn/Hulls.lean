import Orient.Evo.Dyn.Patches

/-! A closed graph for a finite convex hull. For the incidence of two
triangles we project a countable union of closed sets over bounded discs. -/
noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical
namespace Orient.Evo.Dyn
open Concrete

lemma project {α β : Type} [TopologicalSpace α] [TopologicalSpace β] [CompactSpace β]
    {P : α → β → Prop} (h : IsClosed {z : α × β | P z.1 z.2}) :
    IsClosed {a | ∃ b, P a b} := by
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext a; simp

def simplex (ι : Type) [Fintype ι] := {w : ι → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

lemma compact_simplex (ι : Type) [Fintype ι] : CompactSpace (simplex ι) := by
  apply isCompact_iff_compactSpace.mp
  have c : IsClosed (simplex ι) := by
    simp only [simplex,Set.ofPred_and,Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset c ?_
  exact fun w hw => ⟨hw.1,fun i => (Finset.single_le_sum (fun j _ => hw.1 j)
    (Finset.mem_univ i)).trans_eq hw.2⟩

lemma hull_image {ι : Type} [Fintype ι] (v : ι → Plane) :
    convexHull ℝ (range v) = {x | ∃ w : simplex ι, ∑ i, w.val i • v i = x} := by
  ext x
  constructor
  · rw [convexHull_range_eq_exists_affineCombination]
    rintro ⟨s,w,h,t,rfl⟩
    let u := fun i => if i ∈ s then w i else 0
    have d : u ∈ simplex ι := by
      refine ⟨fun i => by unfold u; split; exact h i ‹_›; exact le_rfl,?_⟩
      simpa only [u,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] using t
    refine ⟨⟨u,d⟩,?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ t]
    simp only [u,ite_smul,zero_smul,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rintro ⟨w,rfl⟩
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => w.property.1 i) w.property.2
    (fun i _ => subset_convexHull ℝ _ (mem_range_self _))

lemma hull_closed (I : Finset Lattice) :
    IsClosed {z : Patch × Plane | z.2 ∈ convexHull ℝ (z.1 '' ↑I)} := by
  have := compact_simplex I
  simp only [image_eq_range,hull_image,mem_ofPred_eq]
  apply project
  apply isClosed_eq
  · apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).smul
      ((continuous_apply i.val).comp (continuous_fst.comp continuous_fst))
  fun_prop

lemma hull_incidence (I J K : Finset Lattice) :
    MeasurableSet {X : Patch | convexHull ℝ (X '' ↑I) ∩ convexHull ℝ (X '' ↑J) ⊆
      convexHull ℝ (X '' ↑K)} := by
  let _ := TopologicalSpace.metrizableSpaceMetric Patch
  let C := {z : Patch × Plane | z.2 ∈ convexHull ℝ (z.1 '' ↑I)} ∩
    {z : Patch × Plane | z.2 ∈ convexHull ℝ (z.1 '' ↑J)}
  have hc : IsClosed C := (hull_closed I).inter (hull_closed J)
  obtain ⟨A,ha,_,e,_⟩ := (hull_closed K).isOpen_compl.exists_iUnion_isClosed
  let U (m n : ℕ) := {X : Patch | ∃ v : compactCovering Plane n, (X,v.val) ∈ C ∩ A m}
  have closed (m n : ℕ) : IsClosed (U m n) := by
    have : CompactSpace (compactCovering Plane n) :=
      isCompact_iff_compactSpace.mp (isCompact_compactCovering _ _)
    exact project ((hc.inter (ha m)).preimage
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have b : {X : Patch | convexHull ℝ (X '' ↑I) ∩ convexHull ℝ (X '' ↑J) ⊆
      convexHull ℝ (X '' ↑K)} = (⋃ m, ⋃ n, U m n)ᶜ := by
    ext X
    constructor
    · intro sub bad
      obtain ⟨m,d⟩ := mem_iUnion.mp bad
      obtain ⟨n,⟨v,t,h⟩⟩ := mem_iUnion.mp d
      have z := mem_iUnion.mpr ⟨m,h⟩
      rw [e] at z
      exact z (sub t)
    intro a v hv
    by_contra d
    have b : (X,v) ∈ ⋃ m, A m := by rw [e]; exact d
    obtain ⟨m,hm⟩ := mem_iUnion.mp b
    obtain ⟨n,hn⟩ := mem_iUnion.mp
      (show v ∈ ⋃ n, compactCovering Plane n by rw [iUnion_compactCovering]; trivial)
    exact a (mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨n,⟨v,hn⟩,hv,hm⟩⟩)
  rw [b]
  exact (MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun n => (closed m n).measurableSet).compl

variable {α : Type} [MeasurableSpace α] {Y : α → Patch}

lemma image_mem (y : Measurable Y) (I : Finset Lattice) {v : α → Plane} (m : Measurable v) :
    MeasurableSet {a | v a ∈ Y a '' ↑I} :=
  exists_on I fun i _ => measurableSet_eq_fun ((measurable_pi_apply i).comp y) m

lemma image_inter (y : Measurable Y) (I J : Finset Lattice) :
    MeasurableSet {a | convexHull ℝ (Y a '' ↑I) ∩ convexHull ℝ (Y a '' ↑J) ⊆
      convexHull ℝ (Y a '' ↑I ∩ Y a '' ↑J)} := by
  let K := fun a => I.filter fun i => Y a i ∈ Y a '' ↑J
  have e (a) : Y a '' ↑I ∩ Y a '' ↑J = Y a '' ↑(K a) := by
    ext v
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,h⟩
      exact ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩,rfl⟩
    rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,(Finset.mem_filter.mp hi).1,rfl⟩,(Finset.mem_filter.mp hi).2⟩
  have m : Measurable K := by
    intro B _
    rw [show K ⁻¹' B = ⋃ T ∈ B, K ⁻¹' {T} by ext; simp]
    refine MeasurableSet.biUnion (Set.to_countable _) fun T _ => ?_
    have d : K ⁻¹' {T} = {a | ∀ i, (i ∈ I ∧ Y a i ∈ Y a '' ↑J) ↔ i ∈ T} := by
      ext a; simp only [mem_preimage,mem_singleton_iff,mem_ofPred_eq,K,Finset.ext_iff,Finset.mem_filter]
    rw [d]
    exact all_meas fun i => ((fixed_pred _).inter (image_mem y J
      ((measurable_pi_apply i).comp y))).iff (fixed_pred _)
  simp only [e]
  apply measurableSet_setOfPred.mpr
  exact cases_countable (f := fun a T => convexHull ℝ (Y a '' ↑I) ∩ convexHull ℝ (Y a '' ↑J) ⊆
    convexHull ℝ (Y a '' ↑T)) m fun T => measurableSet_setOfPred.mp (y (hull_incidence I J T))

lemma embedded_meas (V : Finset Lattice) (y : Measurable Y) {S : α → Set Plane} (s : Listed S) :
    MeasurableSet {a | embedded V (Y a) (S a)} := by
  let F := fun i : Lattice × Fin 6 => ({i.1,i.1+eu i.2,i.1+eu (i.2+1)} : Finset Lattice)
  have d (i : Lattice × Fin 6) (a) : {Y a i.1,Y a (i.1+eu i.2),Y a (i.1+eu (i.2+1))} =
      Y a '' ↑(F i) := by simp [F]
  simp only [embedded,d]
  refine forall_on _ fun i _ => MeasurableSet.inter ?_ (forall_on _ fun j _ => image_inter y _ _)
  have e (a) : S a ∩ convexHull ℝ (Y a '' ↑(F i)) ⊆ Y a '' ↑(F i) ↔
      ∀ z ∈ S a, z ∈ convexHull ℝ (Y a '' ↑(F i)) → z ∈ Y a '' ↑(F i) :=
    ⟨fun h _ u v => h ⟨u,v⟩,fun h _ u => h _ u.1 u.2⟩
  change MeasurableSet {a | S a ∩ convexHull ℝ (Y a '' ↑(F i)) ⊆ Y a '' ↑(F i)}
  simp only [e]
  exact s.all fun z m => ((y.prodMk m) (hull_closed _).measurableSet).imp (image_mem y _ m)

end Orient.Evo.Dyn
