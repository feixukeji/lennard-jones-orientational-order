import Order.ReadAtoms

noncomputable section
open LJ Real Finset
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Block
open Concrete Cpl

lemma axis_inner {N : ℕ} {D : Finset Lattice} {f : Lattice → Fin N}
    (inj : Set.InjOn f ↑D) (x : Index D → ℝ) :
    ‖∑ i, x i • coord D f i‖^2 = normSq x := by
  obtain ⟨e,he⟩ := slot_equiv D
  let idx (i : Index D) := finProdFinEquiv (f (slot D i).1,(slot D i).2)
  have distinct : Function.Injective idx := by
    intro i j h
    unfold idx at h
    rw [← he i,← he j] at h
    obtain ⟨a,b⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
    exact e.injective (Prod.ext (Subtype.ext (inj (e i).1.property (e j).1.property a)) b)
  have axis (i : Index D) : coord D f i = EuclideanSpace.single (idx i) 1 := rfl
  rw [← real_inner_self_eq_norm_sq,sum_inner,normSq]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum,sum_eq_single_of_mem i (mem_univ _)]
  · rw [real_inner_self_eq_norm_sq,norm_smul,axis,PiLp.norm_single,norm_one,mul_one,
      Real.norm_eq_abs,sq_abs]
  intro j _ ne
  rw [real_inner_smul_left,real_inner_smul_right,axis,axis,EuclideanSpace.inner_single_left,
    PiLp.single_apply,ite_eq_right (distinct.ne ne.symm),mul_zero,mul_zero,mul_zero]

lemma reads_inj {b : Record} {p : Period} {y : b.Space} {l q : ℝ}
    {G : Pinned.Net b p y l q} {s : G.Sites} {M N : ℕ}
    {D : Finset Lattice} {f : Lattice → Fin N} {A : Vec (N*2) →ₗᵢ[ℝ] InputVec b}
    (openP : G.openAt s M) (sub : D ⊆ ball M) (read : G.Reads D s f A) :
    Set.InjOn f ↑D := by
  intro v hv w hw eq
  obtain ⟨g,inj,mapped⟩ := G.labels_on openP sub ⟨v,hv⟩
  apply inj hv hw
  by_contra ne
  have off := (Pinned.Net.read_single read hv (mapped v hv) 0).1 (g w) ne
  rw [eq,Pinned.Net.read_atom read hw (mapped w hw) 0,ContinuousLinearEquiv.symm_apply_apply,
    Pi.single_eq_same] at off
  have h := congrArg norm off
  rw [LinearIsometryEquiv.norm_map,unitPlane_norm,norm_zero] at h
  exact one_ne_zero h

end Orient.Vib.Block
