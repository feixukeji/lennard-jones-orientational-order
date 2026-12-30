import Order.SpokeChart

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ}
    {G : Net b p y l q} {s : G.Sites} {M N : ℕ} {D : Finset Lattice}
    {f : Lattice → Fin N} {A : Vec (N*2) →ₗᵢ[ℝ] InputVec b}

def variation (D : Finset Lattice) (f : Lattice → Fin N) (A : Vec (N*2) →ₗᵢ[ℝ] InputVec b)
    (ζ : Lattice → ℝ) (T : Patch) :=
  ∑ i : Block.Index D, (Block.cutoff D ζ i ^ 2 * Block.components D T i) • A (Block.coord D f i)

lemma variation_read (openP : G.openAt s M) (sub : D ⊆ ball M) (read : G.Reads D s f A)
    (ζ : Lattice → ℝ) (T : Patch) {x} (hx : x ∈ D) :
    G.readPatch s ((flatten b).symm (variation D f A ζ T)) x = ζ x^2 • T x := by
  have inj := Block.reads_inj openP sub read
  obtain ⟨e,he⟩ := Block.slot_equiv D
  ext j
  obtain ⟨i,hi⟩ := e.surjective (⟨x,hx⟩,j)
  rw [← read _ x hx,Block.field_apply,Block.evaluate_apply,variation,inner_sum,
    PiLp.smul_apply,smul_eq_mul]
  simp only [real_inner_smul_right,A.inner_map_map,Block.coord,Block.cutoff,Block.components,← he]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [hi]
    simp [Mod.axis]
  intro k _ ne
  have diff : finProdFinEquiv (f x,j) ≠ finProdFinEquiv (f (e k).1.val,(e k).2) := by
    intro eq
    obtain ⟨a,c⟩ := Prod.mk.inj (finProdFinEquiv.injective eq)
    apply ne
    apply e.injective
    rw [hi]
    exact Prod.ext (Subtype.ext (inj (e k).1.property hx a.symm)) c.symm
  rw [Mod.axis,Mod.axis,EuclideanSpace.inner_single_left,PiLp.single_apply,
    ite_eq_right diff,mul_zero,mul_zero]

lemma variation_support (openP : G.openAt s M) (sub : D ⊆ ball M) (read : G.Reads D s f A)
    (ζ : Lattice → ℝ) (T : Patch) :
    G.supported s D ζ ((flatten b).symm (variation D f A ζ T)) := by
  intro i hi
  have active : i ∈ G.ext.active := by
    by_contra off
    exact hi (G.at_pin _ _ off)
  obtain ⟨j,_,rfl⟩ := mem_image.mp active
  rw [G.at_map,variation,map_sum,Finset.sum_apply] at hi
  obtain ⟨k,_,live⟩ := exists_ne_zero_of_sum_ne_zero hi
  rw [map_smul,Pi.smul_apply,Block.cutoff,Block.coord] at live
  have hv := Block.slot_mem D k
  refine ⟨_,hv,?_,?_⟩
  · intro hz
    simp [hz] at live
  obtain ⟨m,_,mapped⟩ := mem_image.mp (openP.2 _ (sub hv))
  by_contra off
  have ne : j ≠ m := fun eq => off ((congrArg G.ext.map eq).trans mapped)
  rw [read_atom read hv mapped,ContinuousLinearEquiv.symm_apply_apply,
    Pi.single_eq_of_ne ne,smul_zero] at live
  exact live rfl

end Orient.Vib.Pinned.Net
