import Orient.Swap.Stokes

/-! An unlabelled particle inside the outer polygon lies strictly inside
the core polygon if all intervening triangular faces are empty. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {R : ℕ} {Y : Patch} {x : Plane} {S : Set Plane}

lemma in_patch {v : Lattice} (lo : 3*R ≤ 4*rad v) (hi : 4*rad v ≤ 25*R) :
    v ∈ patch R true := by
  rw [patch,Finset.mem_filter]
  refine ⟨?_,lo,hi⟩
  rw [Concrete.box,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
  unfold rad at hi
  omega

lemma in_extended {v : Lattice} (hv : v ∈ patch R true) : v ∈ extend (patch R true) :=
  Finset.mem_union_left _ hv

lemma spoke_rad (v : Lattice) (i : Fin 6) :
    rad v ≤ rad (v+eu i)+1 ∧ rad (v+eu i) ≤ rad v+1 := by
  fin_cases i <;> simp [rad,eu] <;> omega

lemma full_faces (hR : 4 ≤ R) {v : Lattice} (lo : R ≤ rad v) (hi : rad v ≤ 5*R)
    (i : Fin 6) : (v,i) ∈ faces (patch R true) := by
  have in' (j : Fin 6) : v+eu j ∈ patch R true := by
    have := spoke_rad v j
    exact in_patch (by omega) (by omega)
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨in_patch (v := v) (by omega) (by omega),Finset.mem_univ _⟩,in' i,in' _⟩

lemma next_spoke (v : Lattice) : ∃ i, Concrete.next v = v+eu i := by
  unfold Concrete.next
  dsimp only
  split_ifs
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨3,by rw [sub_eq_add_neg]; rfl⟩
  exact ⟨4,by rw [sub_eq_add_neg]; rfl⟩

lemma face_empty (emb : embedded (patch R true) Y S) (hx : x ∈ S)
    (unlabelled : ∀ v ∈ patch R true, R ≤ rad v → x ≠ Y v) {v : Lattice} {i : Fin 6}
    (face : (v,i) ∈ faces (patch R true))
    (a : R ≤ rad v) (b : R ≤ rad (v+eu i)) (c : R ≤ rad (v+eu (i+1))) :
    x ∉ convexHull ℝ {Y v,Y (v+eu i),Y (v+eu (i+1))} := by
  intro h
  have e := (emb _ face).1 (show x ∈ _ from ⟨hx,h⟩)
  obtain ⟨hv,h₁,h₂⟩ := Finset.mem_filter.mp face
  rcases e with e|e|e
  · exact unlabelled _ (Finset.mem_product.mp hv).1 a e
  · exact unlabelled _ h₁ b e
  exact unlabelled _ h₂ c e

lemma outer_face (hR : 4 ≤ R) {v : Lattice} (hv : v ∈ Concrete.boundary R) :
    ∃ i : Fin 6, Concrete.next v = v + eu (i+1) ∧ R ≤ rad (v+eu i) := by
  have e := boundary_iff.mp hv
  rw [Concrete.next,e]
  unfold rad at e
  split_ifs
  · exact ⟨5,rfl,by simp [rad,eu]; omega⟩
  · exact ⟨0,rfl,by simp [rad,eu]; omega⟩
  · exact ⟨2,by rw [sub_eq_add_neg]; rfl,by simp [rad,eu]; omega⟩
  exact ⟨3,by rw [sub_eq_add_neg]; rfl,by simp [rad,eu]; omega⟩

lemma core_edge (hR : 4 ≤ R) (emb : embedded (patch R true) Y S) (hx : x ∈ S)
    (unlabelled : ∀ v ∈ patch R true, R ≤ rad v → x ≠ Y v) :
    ∀ v ∈ Concrete.boundary R, x ∉ segment ℝ (Y v) (Y (Concrete.next v)) := by
  intro v hv h
  obtain ⟨i,e,t⟩ := outer_face hR hv
  rw [e] at h
  have r := boundary_iff.mp hv
  have u := boundary_iff.mp (next_step (by omega) hv).1
  rw [e] at u
  exact face_empty emb hx unlabelled (full_faces hR r.ge (by omega) i) r.ge t u.ge
    (segment_subset_convexHull (by simp) (by simp) h)

lemma cell_range {v : Lattice} (hv : v ∈ cells (5*R) \ cells R)
    {i j : ℤ} (hi : i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1) :
    R ≤ rad (v+(i,j)) ∧ rad (v+(i,j)) ≤ 5*R := by
  simp only [Finset.mem_sdiff,cells,axis,Finset.mem_product,Finset.mem_Ico] at hv
  simp only [rad,Prod.fst_add,Prod.snd_add]
  omega

lemma cell_empty (hR : 4 ≤ R) (emb : embedded (patch R true) Y S) (hx : x ∈ S)
    (unlabelled : ∀ v ∈ patch R true, R ≤ rad v → x ≠ Y v)
    {v : Lattice} (hv : v ∈ cells (5*R) \ cells R) :
    curl (fun a b => turnAt x (Y a) (Y b)) v = 0 := by
  have va : R ≤ rad v ∧ rad v ≤ 5*R := by
    simpa only [show ((0,0) : Lattice) = 0 from rfl,add_zero] using
      cell_range hv (i := 0) (j := 0) (.inl rfl) (.inl rfl)
  have vb := cell_range hv (i := 1) (j := 1) (.inr rfl) (.inr rfl)
  have vx := (cell_range hv (i := 1) (j := 0) (.inr rfl) (.inl rfl)).1
  have vy := (cell_range hv (i := 0) (j := 1) (.inl rfl) (.inr rfl)).1
  have a : x ∉ convexHull ℝ {Y v,Y (v+(1,0)),Y (v+(0,1))} := by
    have a := face_empty emb hx unlabelled (full_faces hR va.1 va.2 0)
    rw [show eu 0 = (1,0) from rfl,show eu (0+1) = (0,1) from rfl] at a
    exact a va.1 vx vy
  have b : x ∉ convexHull ℝ {Y (v+(1,1)),Y (v+(0,1)),Y (v+(1,0))} := by
    have b := face_empty emb hx unlabelled (full_faces hR vb.1 vb.2 3)
    rw [add_assoc,add_assoc,show (1,1)+eu 3 = (0,1) by decide,
      show (1,1)+eu (3+1) = (1,0) by decide] at b
    exact b vb.1 vy vx
  have c : x ∉ convexHull ℝ {Y (v+(1,0)),Y (v+(1,1)),Y (v+(0,1))} := by
    rwa [show ({Y (v+(1,0)),Y (v+(1,1)),Y (v+(0,1))} : Set Plane) =
        {Y (v+(1,1)),Y (v+(0,1)),Y (v+(1,0))} by ext; simp; tauto]
  have e : x ∉ segment ℝ (Y (v+(0,1))) (Y (v+(1,1))) :=
    fun g => b (segment_subset_convexHull (by simp) (by simp) g)
  dsimp only [curl]
  linarith [angle_add a,angle_add c,turn_reverse e]

lemma inside_core (hR : 4 ≤ R) (emb : embedded (patch R true) Y S) (hx : x ∈ S)
    (unlabelled : ∀ v ∈ patch R true, R ≤ rad v → x ≠ Y v)
    (outside : inside (5*R) Y x) : inside R Y x := by
  let f := fun v w => turnAt x (Y v) (Y w)
  have edge := core_edge hR emb hx unlabelled
  have sm := stokes (by omega : 0 < R) f fun v hv => by
    have h := turn_reverse (edge v hv)
    unfold f
    linarith
  have bg := stokes (by omega : 0 < 5*R) f fun v hv => by
    have h := turn_reverse (outside.1 v hv)
    unfold f
    linarith
  have sub : cells R ⊆ cells (5*R) := by
    intro v hv
    simp only [cells,axis,Finset.mem_product,Finset.mem_Ico] at hv ⊢
    omega
  have eq : ∑ v ∈ cells R, curl f v = ∑ v ∈ cells (5*R), curl f v := by
    exact Finset.sum_subset sub fun v hv n =>
      cell_empty hR emb hx unlabelled (Finset.mem_sdiff.mpr ⟨hv,n⟩)
  exact ⟨edge,outside.2.trans_eq (bg.trans (eq.symm.trans sm.symm))⟩

end Orient.Swap
