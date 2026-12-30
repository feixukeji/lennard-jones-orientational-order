import Order.MassLength
import Order.TraceResolution

noncomputable section
open LJ Real Finset MeasureTheory
open scoped RealInnerProductSpace
namespace Orient.Vib.Pinned.Net
open Concrete Cpl

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)
  {N d : ℕ}

def Reads (S : Finset Lattice) (s : G.Sites) (f : Lattice → Fin N)
    (A : Vec (N*2) →ₗᵢ[ℝ] InputVec b) :=
  ∀ w, ∀ v ∈ S, Block.field f (Block.evaluate A w) v = G.readPatch s ((flatten b).symm w) v

private def blockPlane (i : Fin N) : Vec (N*2) →ₗ[ℝ] Plane where
  toFun u := WithLp.toLp 2 fun j => u (finProdFinEquiv (i,j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma block_inner (u w : Vec (N*2)) :
    ⟪u,w⟫ = ∑ i : Fin N, ⟪blockPlane i u,blockPlane i w⟫ := by
  have e := Equiv.sum_comp (finProdFinEquiv : Fin N × Fin 2 ≃ Fin (N*2))
    (fun j => ⟪u j,w j⟫)
  rw [Fintype.sum_prod_type] at e
  simp only [PiLp.inner_apply]
  exact e.symm

private lemma block_axis (i k : Fin N) (j : Fin 2) :
    blockPlane k (Mod.axis i j) = if k = i then EuclideanSpace.single j 1 else 0 := by
  ext t
  change Mod.axis i j (finProdFinEquiv (k,t)) = _
  by_cases eq : k = i <;> simp [Mod.axis,eq]

private lemma flatten_single_inner (b : Record) (i : Fin b.free) (x : Plane) (w : InputVec b) :
    ⟪flatten b (Pi.single i x),w⟫ = ⟪x,(flatten b).symm w i⟫ := by
  rw [block_inner]
  change (∑ j, ⟪(flatten b).symm (flatten b (Pi.single i x)) j,(flatten b).symm w j⟫) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,sum_eq_single_of_mem i (mem_univ _)]
  · rw [Pi.single_eq_same]
  intro j _ ne
  rw [Pi.single_eq_of_ne ne,inner_zero_left]

private lemma oriented_embedding (b : Record) (r : Fin N ↪ Fin b.free)
    (Q : Fin N → Plane ≃ₗᵢ[ℝ] Plane) :
    ∃ A : Vec (N*2) →ₗᵢ[ℝ] InputVec b, ∀ w i j,
      ⟪A (Mod.axis i j),w⟫ = Q i ((flatten b).symm w (r i)) j := by
  let T : Vec (N*2) →ₗ[ℝ] b.Space :=
    ∑ i : Fin N, (LinearMap.single ℝ (fun _ : Fin b.free => Plane) (r i)).comp
      ((Q i).symm.toLinearEquiv.toLinearMap.comp (blockPlane i))
  have put (u : Vec (N*2)) :
      T u = ∑ i, (Pi.single (r i) ((Q i).symm (blockPlane i u)) : b.Space) := by
    unfold T
    rw [LinearMap.sum_apply]
    rfl
  have atLabel (u : Vec (N*2)) (i : Fin N) :
      T u (r i) = (Q i).symm (blockPlane i u) := by
    rw [put,Finset.sum_apply,sum_eq_single_of_mem i (mem_univ _)]
    · rw [Pi.single_eq_same]
    exact fun j _ ne => Pi.single_eq_of_ne (r.injective.ne ne.symm) _
  let E := (flatten b).toLinearEquiv.toLinearMap.comp T
  have pairing (u : Vec (N*2)) (w : InputVec b) :
      ⟪E u,w⟫ = ∑ i, ⟪blockPlane i u,Q i ((flatten b).symm w (r i))⟫ := by
    change ⟪flatten b (T u),w⟫ = _
    rw [put,map_sum,sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [flatten_single_inner,(Q i).symm.inner_map_eq_flip]
    rfl
  have iso (u w : Vec (N*2)) : ⟪E u,E w⟫ = ⟪u,w⟫ := by
    change ⟪E u,flatten b (T w)⟫ = _
    rw [pairing,block_inner u w]
    simp only [ContinuousLinearEquiv.symm_apply_apply,atLabel,LinearIsometryEquiv.apply_symm_apply]
  refine ⟨E.isometryOfInner iso,fun w i j => ?_⟩
  change ⟪E (Mod.axis i j),w⟫ = _
  rw [pairing,sum_eq_single_of_mem i (mem_univ _)]
  · simp [block_axis,EuclideanSpace.inner_single_left]
  intro k _ ne
  simp [block_axis,ne]

theorem read_embedding {s : G.Sites} {S : Finset Lattice} (openP : G.openAt s d)
    (sub : S ⊆ ball d) (ne : S.Nonempty) :
    ∃ A : Vec (S.card*2) →ₗᵢ[ℝ] InputVec b, G.Reads S s (Block.number S ne) A := by
  obtain ⟨f,inj,hf⟩ := G.labels_on openP sub ne
  let r : Fin S.card ↪ Fin b.free :=
    ⟨fun i => f (Block.point S i),fun i j eq => S.equivFin.symm.injective
      (Subtype.ext (inj (Block.point_mem S i) (Block.point_mem S j) eq))⟩
  let Q (i : Fin S.card) := G.axes false (move G.frame (Block.point S i) s)
  obtain ⟨A,read⟩ := oriented_embedding b r Q
  refine ⟨A,fun w v hv => ?_⟩
  ext j
  rw [Block.field_apply,Block.evaluate_apply,read,readPatch,components,← hf v hv,G.at_map]
  simp [Q,r,Block.point,Block.number,hv]

end Orient.Vib.Pinned.Net
