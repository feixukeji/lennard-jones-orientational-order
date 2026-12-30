import Order.GraphDrive

noncomputable section
open LJ Real Finset
open scoped RealInnerProductSpace Classical
namespace Orient.Vib.Pinned.Net
open Concrete Block

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} {G : Net b p y l q}
    {s : G.Sites} {N : ℕ} {f : Lattice → Fin N} {A : Vec (N*2) →ₗᵢ[ℝ] InputVec b}
    {D : Finset Lattice}

lemma read_atom (read : G.Reads D s f A) {v : Lattice} (hv : v ∈ D)
    {i : Fin b.free} (mapped : G.ext.map i = (move G.frame v s).1) (j : Fin 2) :
    A (Mod.axis (f v) j) = flatten b
      (Pi.single i ((G.axes false (move G.frame v s)).symm (unitPlane j))) := by
  refine ext_inner_right ℝ fun w => ?_
  have unpack (u : InputVec b) :
      ⟪u,w⟫ = ∑ k, ⟪(flatten b).symm u k,(flatten b).symm w k⟫ := by
    have e := Equiv.sum_comp (finProdFinEquiv : Fin b.free × Fin 2 ≃ Fin (b.free*2))
      (fun t => ⟪u t,w t⟫)
    rw [Fintype.sum_prod_type] at e
    simp only [PiLp.inner_apply]
    exact e.symm
  rw [← Block.evaluate_apply,← Block.field_apply f _ v,read w v hv,readPatch,components,
    ← mapped,G.at_map,unpack,ContinuousLinearEquiv.symm_apply_apply,
    sum_eq_single_of_mem i (mem_univ _)]
  · rw [Pi.single_eq_same,(G.axes false (move G.frame v s)).symm.inner_map_eq_flip]
    simp [unitPlane,EuclideanSpace.inner_single_left]
  intro k _ ne
  rw [Pi.single_eq_of_ne ne,inner_zero_left]

lemma read_single (read : G.Reads D s f A) {v : Lattice} (hv : v ∈ D)
    {i : Fin b.free} (mapped : G.ext.map i = (move G.frame v s).1) (j : Fin 2) :
    singleSite i (A (Mod.axis (f v) j)) ∧ ‖A (Mod.axis (f v) j)‖ ≤ 1 := by
  constructor
  · intro k ne
    rw [read_atom read hv mapped j,ContinuousLinearEquiv.symm_apply_apply,
      Pi.single_eq_of_ne ne.symm]
  rw [A.norm_map,Mod.axis,PiLp.norm_single,norm_one]

end Orient.Vib.Pinned.Net
