import Orient.Swap.Loc.Triangles

/-! Empty faces and the intersection condition in `embedded`. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {l : ℝ} {V : Finset Lattice} {F : Patch} {S : Set Plane}

lemma small_triple (x y z : Plane) : ({x,y,z} : Finset Plane).card ≤ 3 := by
  have h := Finset.card_insert_le x ({y,z} : Finset Plane)
  have g := Finset.card_insert_le y ({z} : Finset Plane)
  rw [Finset.card_singleton] at g
  omega

def triple (F : Patch) (i : Lattice × Fin 6) : Finset Plane :=
  {F i.1,F (i.1+eu i.2),F (i.1+eu (i.2+1))}

lemma short_face (hl : 0 < l) (edge : ∀ v ∈ V, ∀ i, v+eu i ∈ V →
    ‖F (v+eu i)-F v‖ ≤ 1.01*l) {i : Lattice × Fin 6} (h : i ∈ faces V) :
    Short l (triple F i) := by
  obtain ⟨hv,ha,hb⟩ := Finset.mem_filter.mp h
  have a := edge _ (Finset.mem_product.mp hv).1 _ ha
  have b := edge _ (Finset.mem_product.mp hv).1 _ hb
  have e : i.1+eu i.2+eu (i.2+2) = i.1+eu (i.2+1) := by
    rw [add_assoc,show eu i.2+eu (i.2+2) = eu (i.2+1) from
      (by decide : ∀ k : Fin 6, eu k+eu (k+2) = eu (k+1)) i.2]
  have c := edge _ ha (i.2+2) (e.symm ▸ hb)
  rw [e] at c
  intro x hx y hy
  simp only [triple,Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    first | assumption | rwa [norm_sub_rev] | rw [sub_self,norm_zero]; positivity

lemma face_points (mem : ∀ v ∈ V, F v ∈ S) {i : Lattice × Fin 6}
    (hi : i ∈ faces V) {x : Plane} (hx : x ∈ triple F i) : ∃ v ∈ V, F v = x ∧ x ∈ S := by
  obtain ⟨a,b,c⟩ := Finset.mem_filter.mp hi
  have v := (Finset.mem_product.mp a).1
  simp only [triple,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact ⟨_,v,rfl,mem _ v⟩
  · exact ⟨_,b,rfl,mem _ b⟩
  exact ⟨_,c,rfl,mem _ c⟩

theorem mesh_embedded (hl : 0 < l) (mem : ∀ v ∈ V, F v ∈ S)
    (edge : ∀ v ∈ V, ∀ i, v+eu i ∈ V → ‖F (v+eu i)-F v‖ ≤ 1.01*l)
    (sep : ∀ v ∈ V, ∀ x ∈ S, x ≠ F v → 0.99*l ≤ ‖x-F v‖) : embedded V F S := by
  have pair {i} (hi : i ∈ faces V) {x y : Plane} (hy : y ∈ triple F i)
      (hx : x ∈ S) (ne : x ≠ y) : 0.99*l ≤ ‖x-y‖ := by
    obtain ⟨v,hv,rfl,_⟩ := face_points mem hi hy
    exact sep _ hv _ hx ne
  intro i hi
  constructor
  · rintro x ⟨hx,h⟩
    have t : Distant l ({x} ∪ triple F i) := by
      intro y hy z hz ne
      simp only [Finset.mem_union,Finset.mem_singleton] at hy hz
      rcases hy with rfl|g <;> rcases hz with rfl|e
      · exact (ne rfl).elim
      · exact pair hi e hx ne
      · rw [norm_sub_rev]; exact pair hi g hx ne.symm
      obtain ⟨_,_,_,m⟩ := face_points mem hi g
      exact pair hi e m ne
    have a : Short l {x} := by
      intro y hy z hz
      rw [Finset.mem_singleton.mp hy,Finset.mem_singleton.mp hz,sub_self,norm_zero]
      positivity
    have hit := hull_meet hl (by simp : ({x} : Finset Plane).card ≤ 3) (small_triple ..)
      a (short_face hl edge hi) t
    simp only [Finset.coe_insert,Finset.coe_singleton,convexHull_singleton] at hit
    dsimp only at h ⊢
    by_contra out
    have e := hit (show x ∈ _ from ⟨rfl,h⟩)
    rw [singleton_inter_of_notMem out,convexHull_empty] at e
    exact e
  intro j hj
  have t : Distant l (triple F i ∪ triple F j) := by
    intro x hx y hy ne
    have m : x ∈ S := by
      rcases Finset.mem_union.mp hx with h|h
      · exact (face_points mem hi h).choose_spec.2.2
      exact (face_points mem hj h).choose_spec.2.2
    rcases Finset.mem_union.mp hy with g|g
    · exact pair hi g m ne
    exact pair hj g m ne
  have h := hull_meet hl (small_triple ..) (small_triple ..) (short_face hl edge hi)
    (short_face hl edge hj) t
  simp only [Finset.coe_insert,Finset.coe_singleton] at h
  exact h

end Orient.Swap
