import Order.VolumeFitAxes
import Order.VolumeStar

/-! A reflected oriented face must be based at the other end of its
tested edge. This preserves both the threshold test and the edge length. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Evo.Volume.Fit
open Concrete

variable {R : ℕ} {b : Bool} {v : Lattice} {Q : Plane ≃ₗᵢ[ℝ] Plane} {d g : Patch}

def Tracks (R : ℕ) (b : Bool) (Q : Plane ≃ₗᵢ[ℝ] Plane) (d g : Patch) :=
  ∀ i ∈ extend (patch R true), g (axis b i) = Q (d i)

lemma patch_mem (b : Bool) (h : v ∈ patch R true) : axis b v ∈ patch R true := by
  rw [patch,Finset.mem_filter,box_axis,radius]
  exact Finset.mem_filter.mp h

lemma extend_mem (b : Bool) (h : v ∈ extend (patch R true)) :
    axis b v ∈ extend (patch R true) := by
  rcases Finset.mem_union.mp h with hv|hv
  · exact Swap.in_extended (patch_mem b hv)
  obtain ⟨⟨w,i⟩,m,rfl⟩ := Finset.mem_image.mp hv
  dsimp only
  rw [plus,StarTransport.axis_eu]
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(axis b w,spoke b i),Finset.mem_product.mpr
      ⟨patch_mem b (Finset.mem_product.mp m).1,Finset.mem_univ _⟩,rfl⟩)

lemma prod_axis {S : Finset Lattice} {f g : Lattice → ℝ}
    (closed : ∀ v ∈ S, axis b v ∈ S) (eq : ∀ v ∈ S, g (axis b v) = f v) :
    ∏ v ∈ S, g v = ∏ v ∈ S, f v := by
  symm
  exact Finset.prod_bij (fun v _ => axis b v) closed (fun _ _ _ _ h => injective b h)
    (fun v hv => ⟨_,closed v hv,twice b v⟩) (fun v hv => (eq v hv).symm)

lemma displacement (h : Tracks R b Q d g) (c : ℝ) :
    (∏ v ∈ extend (patch R true), cap c ‖g v‖) =
      ∏ v ∈ extend (patch R true), cap c ‖d v‖ := by
  refine prod_axis (fun _ => extend_mem b) fun v hv => ?_
  rw [h v hv,Q.norm_map]

private def flip (t : Lattice × Fin 6) := (axis true (t.1 + eu t.2),4 - t.2)

private lemma back (v : Lattice) (i : Fin 6) :
    axis true (v+eu i) + eu (4-i) = axis true v := by
  have e : axis true (eu i) + eu (4-i) = 0 := by fin_cases i <;> decide
  rw [plus,add_assoc,e,add_zero]

private lemma third (v : Lattice) (i : Fin 6) :
    axis true (v+eu i) + eu (4-i+1) = axis true (v+eu (i+1)) := by
  have e : axis true (eu i) + eu (4-i+1) = axis true (eu (i+1)) := by
    fin_cases i <;> decide
  rw [plus,plus,add_assoc,e]

private lemma flip_twice : Function.Involutive flip := by
  rintro ⟨v,i⟩
  simp only [flip,back,twice,sub_sub_cancel]

private lemma flip_mem (t : Lattice × Fin 6) (h : t ∈ faces (patch R true)) :
    flip t ∈ faces (patch R true) := by
  obtain ⟨m,w,u⟩ := Finset.mem_filter.mp h
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨patch_mem true w,Finset.mem_univ _⟩,?_⟩
  simp only [flip,back,third]
  exact ⟨patch_mem true (Finset.mem_product.mp m).1,patch_mem true u⟩

private def edge (R : ℕ) (c : ℝ) (d : Patch) (t : Lattice × Fin 6) :=
  let v := t.1
  let w := v+eu t.2
  let u := v+eu (t.2+1)
  if ∃ y ∈ ({v,w,u} : Finset Lattice), 9*R ≤ 10*rad y ∧ 10*rad y ≤ 61*R then
    cap c ‖d v-d w‖ else 1

private lemma flip_test (R : ℕ) (v w u : Lattice) :
    (∃ y ∈ ({axis true w,axis true v,axis true u} : Finset Lattice),
        9*R ≤ 10*rad y ∧ 10*rad y ≤ 61*R) ↔
      ∃ y ∈ ({v,w,u} : Finset Lattice), 9*R ≤ 10*rad y ∧ 10*rad y ≤ 61*R := by
  simp [radius,or_left_comm]

lemma edges (h : Tracks R b Q d g) (c : ℝ) :
    (∏ t ∈ faces (patch R true), edge R c g t) =
      ∏ t ∈ faces (patch R true), edge R c d t := by
  cases b with
  | false =>
    refine Finset.prod_congr rfl fun t ht => ?_
    obtain ⟨m,w,_⟩ := Finset.mem_filter.mp ht
    have e (v) (hv : v ∈ patch R true) : g v = Q (d v) := h v (Swap.in_extended hv)
    simp only [edge,e _ (Finset.mem_product.mp m).1,e _ w,← map_sub,Q.norm_map]
  | true =>
    symm
    refine Finset.prod_bij (fun t _ => flip t) flip_mem
      (fun _ _ _ _ e => flip_twice.injective e) (fun t ht => ⟨_,flip_mem t ht,flip_twice t⟩) ?_
    intro t ht
    obtain ⟨m,w,_⟩ := Finset.mem_filter.mp ht
    simp only [edge,flip,back,third,flip_test,h _ (Swap.in_extended (Finset.mem_product.mp m).1),
      h _ (Swap.in_extended w),← map_sub,Q.norm_map,norm_sub_rev (d (t.1+eu t.2)) (d t.1)]

end Orient.Evo.Volume.Fit
