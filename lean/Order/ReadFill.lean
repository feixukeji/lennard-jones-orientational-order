import Order.PixelBasis

/-! Put a patch into the coordinates of the free sites. For reconstruction
it suffices to use any one preimage of each free site. -/
noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete Block Cpl

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

def hits (s : G.Sites) (D : Finset Lattice) (i : Fin b.free) :=
  ∃ v ∈ D, G.ext.map i = (move G.frame v s).1

def fill (s : G.Sites) (D : Finset Lattice) : Patch →ₗ[ℝ] InputVec b where
  toFun X := flatten b fun i =>
    if h : G.hits s D i then
      (G.axes false (move G.frame h.choose s)).symm (X h.choose)
    else 0
  map_add' X Y := by
    rw [← map_add]
    congr 1
    funext i
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' c X := by
    rw [RingHom.id_apply,← map_smul]
    congr 1
    funext i
    simp only [Pi.smul_apply]
    split <;> simp

lemma fill_bound (s : G.Sites) (D : Finset Lattice) (X : Patch)
    (bound : ∀ v ∈ D, ‖X v‖ ≤ 2) (i : Fin b.free) :
    ‖(flatten b).symm (G.fill s D X) i‖ ≤ 2 := by
  simp only [fill,LinearMap.coe_mk,AddHom.coe_mk,ContinuousLinearEquiv.symm_apply_apply]
  split
  · rename_i h
    rw [LinearIsometryEquiv.norm_map]
    exact bound _ h.choose_spec.1
  simp

lemma fill_eq (s : G.Sites) (D : Finset Lattice) {X Y : Patch}
    (eq : ∀ v ∈ D, X v = Y v) : G.fill s D X = G.fill s D Y := by
  apply (flatten b).symm.injective
  funext i
  simp only [fill,LinearMap.coe_mk,AddHom.coe_mk,ContinuousLinearEquiv.symm_apply_apply]
  split
  · rename_i h
    rw [eq _ h.choose_spec.1]
  rfl

lemma fill_read (s : G.Sites) (D : Finset Lattice) (z : InputVec b) {X : Patch}
    (read : ∀ v ∈ D, X v = G.readPatch s ((flatten b).symm z) v)
    {i : Fin b.free} (hi : G.hits s D i) :
    (flatten b).symm (G.fill s D X) i = (flatten b).symm z i := by
  simp only [fill,LinearMap.coe_mk,AddHom.coe_mk,ContinuousLinearEquiv.symm_apply_apply,
    dite_eq_left hi]
  rw [read _ hi.choose_spec.1,readPatch,components,LinearIsometryEquiv.symm_apply_apply,
    ← hi.choose_spec.2,G.at_map]

lemma fill_lift (s : G.Sites) (D : Finset Lattice) (z : InputVec b) {X : Patch}
    (read : ∀ v ∈ D, X v = G.readPatch s ((flatten b).symm z) v) (v : Lattice) (hv : v ∈ D) :
    G.lift ((flatten b).symm (G.fill s D X)) (move G.frame v s).1 =
      G.lift ((flatten b).symm z) (move G.frame v s).1 := by
  by_cases active : (move G.frame v s).1 ∈ G.ext.active
  · obtain ⟨i,_,e⟩ := mem_image.mp active
    rw [← e,G.at_map,G.at_map]
    exact G.fill_read s D z read (show G.hits s D i from ⟨v,hv,e⟩)
  rw [G.at_pin _ _ active,G.at_pin _ _ active]

end Orient.Vib.Pinned.Net
