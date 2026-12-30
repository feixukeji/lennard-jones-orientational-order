import Order.VolumeSceneDefs

/-! Action of an axis exchange on the labelled collar and both tested patches. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Evo.Volume
open Concrete StarTransport

variable {a : Params} {j R n : ℕ} {v : Lattice} {o : Bool}
  {f X : Patch} {e : Plane ≃ᵢ Plane} {b : Bool}

lemma axis_injective (b : Bool) : Function.Injective (axis b) :=
  (show Function.Involutive (axis b) from axis_inv b).injective

lemma axis_rad (b : Bool) (v : Lattice) : rad (axis b v) = rad v := by
  cases b with
  | false => rfl
  | true => exact max_comm _ _

lemma axis_band (b : Bool) : axis b v ∈ band a j ↔ v ∈ band a j := by
  simp only [band,mem_ofPred_eq,axis_rad]

lemma axis_boundary (b : Bool) :
    axis b v ∈ Concrete.boundary n ↔ v ∈ Concrete.boundary n := by
  rw [Swap.boundary_iff,Swap.boundary_iff,axis_rad]

lemma axis_patch (b : Bool) : axis b v ∈ patch R o ↔ v ∈ patch R o := by
  simp only [patch,Finset.mem_filter,Evo.mem_box,axis_rad]

private lemma extend_map (b : Bool) (hv : v ∈ extend (patch R o)) :
    axis b v ∈ extend (patch R o) := by
  rcases Finset.mem_union.mp hv with h|h
  · exact Finset.mem_union_left _ ((axis_patch b).mpr h)
  obtain ⟨⟨u,i⟩,hu,rfl⟩ := Finset.mem_image.mp h
  refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(axis b u,spoke b i),
    Finset.mem_product.mpr ⟨(axis_patch b).mpr (Finset.mem_product.mp hu).1,
      Finset.mem_univ _⟩,?_⟩)
  simp only [axis_add,axis_eu]

lemma axis_extend (b : Bool) : axis b v ∈ extend (patch R o) ↔ v ∈ extend (patch R o) :=
  ⟨fun h => by simpa only [axis_inv] using extend_map b h,extend_map b⟩

lemma band_patch (o : Bool) (hv : v ∈ band a j) : v ∈ patch (a.R j) o := by
  obtain ⟨lo,hi⟩ := hv
  rw [patch,Finset.mem_filter,Evo.mem_box]
  cases o <;> simp only [↓reduceIte,reduceCtorEq] <;> omega

lemma boundary_band (hv : v ∈ Concrete.boundary (5*a.R j)) : v ∈ band a j := by
  have h := Swap.boundary_iff.mp hv
  exact ⟨h.ge,by omega⟩

lemma twist_axis (e : Plane ≃ᵢ Plane) (b : Bool) (f : Patch) (hv : v ∈ band a j) :
    twist a j e b f (axis b v) = e (f v) := by
  rw [twist,ite_eq_left ((axis_band b).mpr hv),axis_inv]

lemma patchImage_eq (e : Plane ≃ᵢ Plane) (b : Bool) (X : Patch) (hv : v ∈ extend (patch R o)) :
    patchImage R o e b X v = e (X (axis b v)) := ite_eq_left hv

lemma patchImage_axis (e : Plane ≃ᵢ Plane) (b : Bool) (X : Patch) (hv : v ∈ extend (patch R o)) :
    patchImage R o e b X (axis b v) = e (X v) := by
  rw [patchImage_eq _ _ _ ((axis_extend b).mpr hv),axis_inv]

lemma patchImage_inj (e : Plane ≃ᵢ Plane) (b : Bool)
    (inj : InjOn X ↑(extend (patch R o))) :
    InjOn (patchImage R o e b X) ↑(extend (patch R o)) := by
  intro v hv w hw eq
  rw [patchImage_eq _ _ _ hv,patchImage_eq _ _ _ hw] at eq
  exact axis_injective b (inj ((axis_extend b).mpr hv) ((axis_extend b).mpr hw) (e.injective eq))

lemma patchImage_inverse (R : ℕ) (o : Bool) (e : Plane ≃ᵢ Plane) (b : Bool) (X : Patch) :
    patchImage R o e.symm b (patchImage R o e b X) = X := by
  funext v
  by_cases h : v ∈ extend (patch R o)
  · rw [patchImage_eq _ _ _ h,patchImage_axis _ _ _ h,e.symm_apply_apply]
  simp only [patchImage,ite_eq_right h]

end Orient.Evo.Volume
