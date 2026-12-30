import Order.StrongWall

noncomputable section
open LJ Real Finset MeasureTheory
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

def sampleMap (phys : Bool) (s : G.Sites) (w : Lattice) : InputVec b →L[ℝ] Plane :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := fun z => G.diff phys ((flatten b).symm z) s w
       map_add' := by
         intro x y
         simpa using G.diff_linear phys ((flatten b).symm x) ((flatten b).symm y) 1 s w
       map_smul' := by
         intro t x
         have zero : G.diff phys 0 s w = 0 := by
           simpa only [one_smul, add_zero, left_eq_add] using G.diff_linear phys 0 0 1 s w
         simpa [zero] using G.diff_linear phys 0 ((flatten b).symm x) t s w
    } : InputVec b →ₗ[ℝ] Plane))

theorem sample_mass (phys : Bool) (s : G.Sites) (w : Lattice) (z : InputVec b) :
    ‖G.sampleMap phys s w z‖^2 ≤ 4*‖z‖^2 := by
  let u := (flatten b).symm z
  have mass : ∑ i, ‖G.lift u i‖^2 = ‖z‖^2 := by
    have h := G.component_mass phys z
    rw [Fintype.sum_prod_type, sum_comm] at h
    simp only [components, LinearIsometryEquiv.norm_map, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
    exact mul_left_cancel₀ (by norm_num : (6:ℝ) ≠ 0) h
  have point (r : G.Sites) : ‖G.components phys u r‖^2 ≤ ‖z‖^2 := by
    rw [components, LinearIsometryEquiv.norm_map, ← mass]
    exact single_le_sum (f := fun i => ‖G.lift u i‖^2) (fun _ _ => sq_nonneg _) (mem_univ r.1)
  change ‖G.diff phys u s w‖^2 ≤ _
  rw [G.diff_eq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (add_sq_le.trans ?_)
  linarith only [point (move G.frame w s), point s]

end Orient.Vib.Pinned.Net
