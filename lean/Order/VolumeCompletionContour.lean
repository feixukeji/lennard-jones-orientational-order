import Order.VolumeCompletionAxes
import Order.ShiftWinding

/-! Transport oriented edges. For a reflection the image of an edge
starts at the image of its final vertex, so the two sign changes cancel. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Evo.Volume.Contour
open Concrete

variable {n : ℕ} {v : Lattice} {e : Plane ≃ᵢ Plane} {b : Bool} {F G : Patch}

private lemma reverse_next (hn : 0 < n) (hv : v ∈ Concrete.boundary n) :
    Concrete.next (Concrete.next v).swap = v.swap := by
  have h := Swap.boundary_iff.mp hv
  have h' : rad (Concrete.next v).swap = n := by
    simpa only [rad,Prod.fst_swap,Prod.snd_swap,max_comm] using
      Swap.boundary_iff.mp (Swap.next_step hn hv).1
  rw [Concrete.next,h',Concrete.next,h]
  unfold rad at h
  simp only [Prod.fst_swap,Prod.snd_swap]
  split_ifs <;> simp_all only [Prod.ext_iff,Prod.fst_swap,Prod.snd_swap,Prod.fst_add,
    Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> omega

private def edge (b : Bool) (v : Lattice) := if b then (Concrete.next v).swap else v

private lemma edge_mem (b : Bool) (hn : 0 < n) (hv : v ∈ Concrete.boundary n) :
    edge b v ∈ Concrete.boundary n := by
  cases b with
  | false => exact hv
  | true => exact (axis_boundary true).mpr (Swap.next_step hn hv).1

private lemma edge_twice (b : Bool) (hn : 0 < n) (hv : v ∈ Concrete.boundary n) :
    edge b (edge b v) = v := by
  cases b with
  | false => rfl
  | true => exact congrArg Prod.swap (reverse_next hn hv)

private lemma reindex (b : Bool) (hn : 0 < n) (f : Lattice → ℝ) :
    ∑ i ∈ Concrete.boundary n, f i = ∑ i ∈ Concrete.boundary n, f (edge b i) := by
  symm
  refine Finset.sum_bij (fun i _ => edge b i) (fun _ hi => edge_mem b hn hi)
    (fun _ hi _ hj eq => ?_) (fun i hi => ⟨_,edge_mem b hn hi,edge_twice b hn hi⟩)
    (fun _ _ => rfl)
  exact (edge_twice b hn hi).symm.trans ((congrArg (edge b) eq).trans (edge_twice b hn hj))

private lemma segment_map (e : Plane ≃ᵢ Plane) (x y u : Plane) :
    e x ∈ segment ℝ (e y) (e u) ↔ x ∈ segment ℝ y u := by
  have h : e '' segment ℝ y u = segment ℝ (e y) (e u) :=
    image_segment ℝ e.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap y u
  rw [← h,e.injective.mem_set_image]

private lemma phase_map (he : handed e b) (x y u : Plane) :
    Swap.phase (e y-e x) (e u-e x) =
      if b then Swap.phase (u-x) (y-x) else Swap.phase (y-x) (u-x) := by
  have dot : inner ℝ (e y-e x) (e u-e x) = inner ℝ (y-x) (u-x) := by
    rw [← StarTransport.linear_part e x y,← StarTransport.linear_part e x u,
      e.toRealLinearIsometryEquiv.inner_map_map]
  rw [inner_coord,inner_coord] at dot
  cases b with
  | false => simp only [Swap.phase,he x y u,dot,reduceCtorEq,↓reduceIte]
  | true =>
    simp only [Swap.phase,he x y u,dot,↓reduceIte]
    apply Complex.ext <;> simp only [Local.cross] <;> ring

private lemma edge_map (he : handed e b) (hn : 0 < n)
    (eq : ∀ v ∈ Concrete.boundary n, G (axis b v) = e (F v))
    (x : Plane) (hv : v ∈ Concrete.boundary n) :
    (e x ∈ segment ℝ (G (edge b v)) (G (Concrete.next (edge b v))) ↔
      x ∈ segment ℝ (F v) (F (Concrete.next v))) ∧
    Swap.phase (G (edge b v)-e x) (G (Concrete.next (edge b v))-e x) =
      Swap.phase (F v-x) (F (Concrete.next v)-x) := by
  have next := (Swap.next_step hn hv).1
  cases b with
  | false =>
    change (e x ∈ segment ℝ (G v) (G (Concrete.next v)) ↔ _) ∧
      Swap.phase (G v-e x) (G (Concrete.next v)-e x) = _
    rw [show G v = _ from eq v hv,show G (Concrete.next v) = _ from eq _ next]
    exact ⟨segment_map ..,phase_map he _ _ _⟩
  | true =>
    have start : G (edge true v) = e (F (Concrete.next v)) := eq _ next
    have last : G (Concrete.next (edge true v)) = e (F v) :=
      (congrArg G (reverse_next hn hv)).trans (eq _ hv)
    rw [start,last,segment_symm ℝ (e (F (Concrete.next v))),segment_map]
    exact ⟨Iff.rfl,phase_map he _ _ _⟩

lemma interior (he : handed e b) (hn : 0 < n)
    (eq : ∀ v ∈ Concrete.boundary n, G (axis b v) = e (F v)) (x : Plane) :
    inside n G (e x) ↔ inside n F x := by
  unfold inside
  apply and_congr
  · constructor
    · intro h v hv m
      exact h _ (edge_mem b hn hv) ((edge_map he hn eq x hv).1.mpr m)
    intro h v hv m
    have hh := (edge_map he hn eq x (edge_mem b hn hv)).1
    rw [edge_twice b hn hv] at hh
    exact h _ (edge_mem b hn hv) (hh.mp m)
  apply iff_of_eq
  apply congrArg (fun t : ℝ => Real.pi < t)
  rw [reindex b hn]
  exact Finset.sum_congr rfl fun _ hv => congrArg Complex.arg (edge_map he hn eq x hv).2

lemma area (he : handed e b) (hn : 0 < n)
    (eq : ∀ v ∈ Concrete.boundary n, G (axis b v) = e (F v)) :
    (∑ v ∈ Concrete.boundary n, Local.cross (G v) (G (Concrete.next v))) =
      ∑ v ∈ Concrete.boundary n, Local.cross (F v) (F (Concrete.next v)) := by
  have h := (Swap.End.shifted_contour (F := fun v => G v-e 0) (G := G) (z := e 0)
    hn (fun v _ => (sub_add_cancel _ _).symm)).2
  refine h.trans ?_
  rw [reindex b hn]
  refine Finset.sum_congr rfl fun v hv => ?_
  simpa only [Swap.phase,sub_zero] using congrArg Complex.im (edge_map he hn eq 0 hv).2

end Orient.Evo.Volume.Contour
