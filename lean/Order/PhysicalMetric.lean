import Order.PhysicalFamily

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q c t : ℝ} (G : Net b p y l q)

def physicalCost (A : Frames b) (c t : ℝ) (z : InputVec b) :=
  c/2*G.gradient true (axesBack A z) + t*‖z‖^2

theorem physical_basis (A : Frames b) (hc : 0 < c) (ht : 0 < t) :
    ∃ (d : ℕ) (E : InputVec b ≃ₗ[ℝ] Vec d), ∀ z, ‖E z‖^2 = G.physicalCost A c t z := by
  let V := PiLp 2 (fun _ : Fin b.free ⊕ G.Sites => Plane)
  let F : InputVec b →ₗ[ℝ] V :=
    { toFun := fun z => WithLp.toLp 2 (Sum.elim
        (fun i => √t • (flatten b).symm z i)
        (fun s => (√c/2) • G.sampleMap true s (eu 0) (flatten b (axesBack A z))))
      map_add' := by
        intro x y
        ext1 i
        cases i <;> simp only [Sum.elim_inl,Sum.elim_inr,map_add,Pi.add_apply,smul_add] <;> rfl
      map_smul' := by
        intro r z
        ext1 i
        cases i <;> simp only [RingHom.id_apply,Sum.elim_inl,Sum.elim_inr,
          map_smul,Pi.smul_apply] <;> exact smul_comm _ _ _ }
  have inj : Function.Injective F := by
    intro x y eq
    apply (flatten b).symm.injective
    funext i
    exact smul_right_injective Plane (Real.sqrt_pos.mpr ht).ne'
      (congrArg (fun z : V => z (.inl i)) eq)
  let e := LinearEquiv.ofInjective F inj
  let B := stdOrthonormalBasis ℝ (LinearMap.range F)
  refine ⟨_,e.trans B.repr.toLinearEquiv,fun z => ?_⟩
  change ‖B.repr (e z)‖^2 = _
  rw [LinearIsometryEquiv.norm_map]
  change ‖F z‖^2 = _
  have step (s : G.Sites) : G.sampleMap true s (eu 0) (flatten b (axesBack A z)) =
      G.components true (axesBack A z) (stride G.frame 0 s) - G.components true (axesBack A z) s := by
    change G.diff true ((flatten b).symm (flatten b (axesBack A z))) s (eu 0) = _
    rw [ContinuousLinearEquiv.symm_apply_apply,G.diff_eq,stride_single]
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_sum_type]
  change (∑ i : Fin b.free, ‖√t • (flatten b).symm z i‖^2) +
    (∑ s : G.Sites, ‖(√c/2) • G.sampleMap true s (eu 0) (flatten b (axesBack A z))‖^2) = _
  simp only [step,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_pow,Real.sq_sqrt ht.le,
    Real.sq_sqrt hc.le,← Finset.mul_sum]
  rw [unflatten_mass,G.stride_energy,physicalCost]
  ring

end Orient.Vib.Pinned.Net
