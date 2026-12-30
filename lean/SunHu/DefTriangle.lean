import SunHu.DefBary

/-! Unordered lifted faces of good sites. Different cyclic orders
and opposite orientations describe the same three vertices. Distinct
faces have disjoint interiors. -/
open LJ LJ.Low Real Finset MeasureTheory Metric
open scoped Classical
noncomputable section
namespace SunHu.Defect.Hex
open Kernel (Index)

variable {p : Powers} {ι : Type} {M r θ : ℝ} {x : ι → Plane} {F : Finset ι}
  {q u : Corners ι}

def vertices (q : Corners ι) := ({q.1,q.2.1,q.2.2} : Finset (ι × Index))

def border (M : ℝ) (x : ι → Plane) (q : Corners ι) :=
  skeleton (Kernel.lift M x q.1) (Kernel.lift M x q.2.1) (Kernel.lift M x q.2.2)

theorem border_null (M : ℝ) (x : ι → Plane) (q : Corners ι) :
    volume (border M x q) = 0 := skeleton_null _ _ _

theorem belongs (h : presentFace M θ x F q) (i) (k : i ∈ vertices q) :
    i.1 ∉ F := by
  simp only [vertices,mem_insert,mem_singleton] at k
  rcases k with rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1

theorem small_pair (s : θ ≤ 1/50) (h : presentFace M θ x F q)
    (i) (a : i ∈ vertices q) (j) (b : j ∈ vertices q) :
    ‖Kernel.lift M x i-Kernel.lift M x j‖^2 ≤ 51/50 := by
  have aux (v w : Plane) (t : edge θ (v-w)) :
      ‖v-w‖^2 ≤ 51/50 ∧ ‖w-v‖^2 ≤ 51/50 := by
    rw [norm_sub_rev w v]
    exact ⟨by linarith [(abs_le.mp t).2],by linarith [(abs_le.mp t).2]⟩
  obtain ⟨_,_,_,a₁,a₂,a₃⟩ := h
  have k₁ := aux _ _ a₁
  have k₂ := aux _ _ a₂
  have k₃ := aux _ _ a₃
  simp only [vertices,mem_insert,mem_singleton] at a b
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;>
    first | exact k₁.1 | exact k₁.2 | exact k₂.1 | exact k₂.2 | exact k₃.1 | exact k₃.2 | norm_num

theorem edge_distinct (v w : Plane) (s : θ ≤ 1/50) (t : edge θ (v-w)) : v ≠ w := by
  intro h
  unfold edge at t
  rw [h,sub_self,norm_zero] at t
  norm_num at t
  linarith

theorem vertex_count (s : θ ≤ 1/50) (h : presentFace M θ x F q) :
    (vertices q).card = 3 := by
  obtain ⟨_,_,_,a₁,a₂,a₃⟩ := h
  have z (i j) (t : edge θ (Kernel.lift M x i-Kernel.lift M x j)) : j ≠ i :=
    fun e => edge_distinct _ _ s t (congrArg _ e.symm)
  simp [vertices,z _ _ a₁,z _ _ a₂,z _ _ a₃]

theorem labels_distinct (mp : 2 < M) (s : θ ≤ 1/50) (h : presentFace M θ x F q) :
    Set.InjOn (@Prod.fst ι Index) (vertices q) := by
  rintro ⟨i,a⟩ hi ⟨j,b⟩ hj e
  change i = j at e
  subst j
  by_contra ne
  have d : a-b ≠ 0 := sub_ne_zero.mpr (fun w => ne (by rw [w]))
  have l := norm_triPoint_pos (show 0 < M by linarith) d
  have k := small_pair s h _ hi _ hj
  simp only [Kernel.lift,add_sub_add_left_eq_sub,←map_sub] at k
  change ‖triPoint M (a-b)‖^2 ≤ 51/50 at k
  nlinarith

variable [Fintype ι]

theorem star_sep (s : θ ≤ 1/50) (rp : 0 < r)
    (sp : Kernel.Separated (Kernel.lift M x) r) {i j : ι × Index}
    (h : i.1 ∉ failed p M θ x) (ne : i ≠ j) :
    49/50 ≤ ‖Kernel.lift M x i-Kernel.lift M x j‖^2 := by
  have t : test p M x i.1 θ :=
    by_contra fun k => h (mem_filter.mpr ⟨mem_univ _,k⟩)
  obtain ⟨f,_,all,e,_⟩ := lifted_test t
  have d : Kernel.lift M x j ≠ Kernel.lift M x i := by
    intro m
    have k := sp j i ne.symm
    rw [m,dist_self] at k
    exact (lt_irrefl _ (rp.trans k))
  rw [norm_sub_rev]
  by_cases l : ‖Kernel.lift M x j-Kernel.lift M x i‖ ≤ 13/10*1
  · obtain ⟨k,w⟩ := all _ (Set.mem_range_self _) d l
    rw [←w]
    linarith [(abs_le.mp (e k)).1]
  · push Not at l
    nlinarith


theorem same_face (s : θ ≤ 1/50) (rp : 0 < r)
    (sp : Kernel.Separated (Kernel.lift M x) r)
    (h : presentFace M θ x (failed p M θ x) q)
    (k : presentFace M θ x (failed p M θ x) u)
    {z : Plane} (t₁ : z ∈ tile M x q) (t₂ : z ∈ tile M x u)
    (a : z ∉ border M x q) (b : z ∉ border M x u) :
    vertices q = vertices u := by
  let S := vertices q ∪ vertices u
  have c : S.card ≤ 6 := (card_union_le _ _).trans (by
    rw [vertex_count s h,vertex_count s k])
  have d (i) (hi : i ∈ S) (j) (_ : j ∈ S) (ne : i ≠ j) :
      49/50 ≤ ‖Kernel.lift M x i - Kernel.lift M x j‖^2 := by
    apply star_sep (p:=p) s rp sp _ ne
    exact (mem_union.mp hi).elim (belongs h i) (belongs k i)
  have i : vertices q ⊆ S := subset_union_left
  have j : vertices u ⊆ S := subset_union_right
  have z₁ : Bary (vertices q) S (Kernel.lift M x) z := bary (i:=q.1) (j:=q.2.1) (k:=q.2.2) i t₁ a
  have z₂ : Bary (vertices u) S (Kernel.lift M x) z := bary (i:=u.1) (j:=u.2.1) (k:=u.2.2) j t₂ b
  exact Subset.antisymm (z₁.subset z₂ c i d (small_pair s h) (small_pair s k))
    (z₂.subset z₁ c j d (small_pair s k) (small_pair s h))

omit [Fintype ι] in
theorem near_corner {v w u y z : Plane} (h : Triangle (w-v) (u-v) (z-v))
    (a : ‖v-y‖ ≤ 2) (b : ‖w-y‖ ≤ 2) (c : ‖u-y‖ ≤ 2) : dist z y ≤ 2 := by
  obtain ⟨B,C,bp,cp,t,e⟩ := h
  let A := 1-B-C
  have ap : 0 ≤ A := by unfold A;linarith
  have k : z-y = A • (v-y)+B • (w-y)+C • (u-y) := by
    rw [sub_eq_iff_eq_add.mp e]
    unfold A
    module
  rw [dist_eq_norm,k]
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  rw [norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ap,abs_of_nonneg bp,abs_of_nonneg cp]
  have l := mul_le_mul_of_nonneg_left a ap
  unfold A at *
  linarith [mul_le_mul_of_nonneg_left b bp,mul_le_mul_of_nonneg_left c cp]

omit [Fintype ι] in
theorem near_all (s : θ ≤ 1/50) (h : presentFace M θ x F q)
    {z : Plane} (t : z ∈ tile M x q) {v : ι × Index} (k : v ∈ vertices q) :
    dist z (Kernel.lift M x v) ≤ 2 := by
  have e (i) (a : i ∈ vertices q) : ‖Kernel.lift M x i-Kernel.lift M x v‖ ≤ 2 :=
    le_of_sq_le_sq (by linarith [small_pair s h i a v k]) (by norm_num)
  exact near_corner t (e _ (by simp [vertices])) (e _ (by simp [vertices]))
    (e _ (by simp [vertices]))

end SunHu.Defect.Hex
