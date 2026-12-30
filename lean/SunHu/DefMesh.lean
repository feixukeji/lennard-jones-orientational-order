import SunHu.DefTriangle

/-! Finite mesh of all lifted faces meeting the fundamental cell.
Lifted faces are grouped by the unordered set of their three vertices,
so that cyclic orderings and reflections introduce no extra area. -/
open LJ LJ.Low Finset MeasureTheory Metric
open scoped Classical
noncomputable section
namespace SunHu.Defect.Hex
open Kernel (Index)

variable {p : Powers} {ι : Type} [Fintype ι] {M r θ : ℝ} {x : ι → Plane}

omit [Fintype ι] in
theorem finite_vertices (rp : 0 < r) (sp : Kernel.Separated (Kernel.lift M x) r) :
    Set.Finite {i | ‖Kernel.lift M x i‖ ≤ M+2} := by
  let _ : TopologicalSpace ι := ⊥
  let _ : DiscreteTopology ι := ⟨rfl⟩
  have t := isClosedEmbedding_of_pairwise_le_dist (f:=Kernel.lift M x) rp
    (fun i j ne => (sp i j ne).le)
  simpa only [Set.preimage_ofPred_eq,closedBall,dist_zero_right] using
    (t.isCompact_preimage (isCompact_closedBall (0:Plane) (M+2))).finite_of_discrete

structure Mesh (p : Powers) (M θ : ℝ) (x : ι → Plane) where
  Q : Finset (Corners ι)
  exact : ∀ q ∈ Q, presentFace M θ x (failed p M θ x) q
  complete : ∀ q, presentFace M θ x (failed p M θ x) q →
    ∀ z ∈ cell0 M, z ∈ tile M x q → q ∈ Q

def mesh (p : Powers) (mp : 0 < M) (s : θ ≤ 1/50)
    (rp : 0 < r) (sp : Kernel.Separated (Kernel.lift M x) r) : Mesh p M θ x where
  Q :=
    let S := (finite_vertices rp sp).toFinset
    (S ×ˢ S ×ˢ S).filter (presentFace M θ x (failed p M θ x))
  exact := fun _ h => (mem_filter.mp h).2
  complete := by
    intro q h z hz t
    let S := (finite_vertices rp sp).toFinset
    have k (i) (hi : i ∈ vertices q) : i ∈ S := by
      apply (finite_vertices rp sp).mem_toFinset.mpr
      change ‖Kernel.lift M x i‖ ≤ M+2
      have a := near_all s h t hi
      rw [dist_comm,dist_eq_norm] at a
      linarith [cell0_norm mp hz,norm_le_norm_sub_add (Kernel.lift M x i) z]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨k _ (by simp [vertices]),mem_product.mpr
      ⟨k _ (by simp [vertices]),k _ (by simp [vertices])⟩⟩,h⟩

namespace Mesh
variable (c : Mesh p M θ x)
def tags := c.Q.image vertices
def sets (v : Finset (ι × Index)) :=
  ⋃ q ∈ c.Q.filter (fun q => vertices q = v), tile M x q

theorem mem {v : Finset (ι × Index)} {z : Plane} :
    z ∈ c.sets v ↔ ∃ q ∈ c.Q, vertices q = v ∧ z ∈ tile M x q := by
  simp [sets,and_assoc]

theorem measurable (v : Finset (ι × Index)) : MeasurableSet (c.sets v) := by
  apply MeasurableSet.biUnion (countable_toSet _)
  intro q _
  exact ((triangle_closed _ _).preimage
    (continuous_id'.sub (continuous_const (y:=Kernel.lift M x q.1)))).measurableSet

theorem surrounds (s : θ ≤ 1/50) (v : Finset (ι × Index)) (i : ι)
    (e : i ∈ v.image Prod.fst) : c.sets v ⊆ Kernel.around M (x i) 2 := by
  intro z hz
  obtain ⟨q,w,rfl,t⟩ := c.mem.mp hz
  obtain ⟨⟨i,d⟩,l,rfl⟩ := mem_image.mp e
  exact Set.mem_iUnion.mpr ⟨d,mem_closedBall.mpr (near_all s (c.exact _ w) t l)⟩

theorem size (mp : 2 < M) (s : θ ≤ 1/50) (v) (e : v ∈ c.tags) :
    (v.image Prod.fst).card = 3 := by
  obtain ⟨q,h,rfl⟩ := mem_image.mp e
  rw [card_image_of_injOn (labels_distinct mp s (c.exact _ h)),vertex_count s (c.exact _ h)]


theorem ae_disjoint (s : θ ≤ 1/50) (rp : 0 < r) (sp : Kernel.Separated (Kernel.lift M x) r)
    {v w : Finset (ι × Index)} (ne : v ≠ w) :
    AEDisjoint (Kernel.area M) (c.sets v) (c.sets w) := by
  let E := ⋃ q ∈ c.Q, border M x q
  have h : volume E = 0 := by
    apply le_antisymm _ bot_le
    apply (measure_biUnion_finset_le c.Q (border M x)).trans
    simp [border_null]
  have k : Kernel.area M E = 0 := by
    rw [Kernel.area,Measure.smul_apply,smul_eq_mul]
    have q : volume.restrict (cell0 M) E = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans h.le) bot_le
    rw [q,mul_zero]
  apply measure_mono_null _ k
  rintro z ⟨a,b⟩
  obtain ⟨i,hi,rfl,t⟩ := c.mem.mp a
  obtain ⟨j,hj,rfl,u⟩ := c.mem.mp b
  by_contra d
  apply ne
  have out (q) (hq : q ∈ c.Q) : z ∉ border M x q :=
    fun m => d (Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨hq,m⟩⟩)
  exact same_face s rp sp (c.exact _ hi) (c.exact _ hj) t u (out _ hi) (out _ hj)

theorem filled :
    Filled M θ x (failed p M θ x) (⋃ v ∈ c.tags, c.sets v) := by
  intro a b d i j k u v w z hz t
  have l : (a,b,d) ∈ c.Q := c.complete _ ⟨i,j,k,u,v,w⟩ _ hz t
  exact Set.mem_iUnion.mpr ⟨vertices (a,b,d),Set.mem_iUnion.mpr ⟨mem_image_of_mem _ l,
    c.mem.mpr ⟨_,l,rfl,t⟩⟩⟩

theorem area_exact :
    (Kernel.area M).real (⋃ v ∈ c.tags, c.sets v) =
      (Kernel.area M).real (occupied M θ x (failed p M θ x)) := by
  have t : (⋃ v ∈ c.tags, c.sets v) ∩ cell0 M =
      occupied M θ x (failed p M θ x) ∩ cell0 M := by
    ext z
    constructor
    · rintro ⟨hz,l⟩
      obtain ⟨v,e⟩ := Set.mem_iUnion.mp hz
      obtain ⟨_,m⟩ := Set.mem_iUnion.mp e
      obtain ⟨q,hq,_,u⟩ := c.mem.mp m
      exact ⟨Set.mem_iUnion.mpr ⟨⟨_,c.exact _ hq⟩,u⟩,l⟩
    · rintro ⟨hz,l⟩
      obtain ⟨⟨⟨i,j,k⟩,a,b,d,u,v,w⟩,q⟩ := Set.mem_iUnion.mp hz
      exact ⟨c.filled i j k a b d u v w z l q,l⟩
  rw [measureReal_def,measureReal_def,Kernel.area,Measure.smul_apply,Measure.smul_apply,
    Measure.restrict_apply' (measurableSet_cell0 _),
    Measure.restrict_apply' (measurableSet_cell0 _),t]

end Mesh
end SunHu.Defect.Hex
