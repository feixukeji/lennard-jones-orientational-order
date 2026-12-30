import Order.GraphMoments

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

lemma component_mass (phys : Bool) (v : InputVec b) :
    ∑ s, ‖G.components phys ((flatten b).symm v) s‖^2 = 6*‖v‖^2 := by
  let u := (flatten b).symm v
  have mass : ∑ i, ‖u i‖^2 = ‖v‖^2 := by
    have eq := Equiv.sum_comp (finProdFinEquiv : Fin b.free × Fin 2 ≃ Fin (b.free*2))
      (fun j => ‖v j‖^2)
    rw [Fintype.sum_prod_type] at eq
    simp only [EuclideanSpace.norm_sq_eq]
    exact eq
  have total : ∑ i, ‖G.lift u i‖^2 = ‖v‖^2 := by
    calc
      _ = ∑ i ∈ G.ext.active, ‖G.lift u i‖^2 := by
        symm
        refine sum_subset (subset_univ _) fun i _ hi => ?_
        simp [G.at_pin u i hi]
      _ = _ := by
        rw [Extension.active, sum_image G.ext.map.injective.injOn]
        simpa only [G.at_map] using mass
  change (∑ s, ‖G.components phys u s‖^2) = _
  rw [Fintype.sum_prod_type, sum_comm]
  simp [components, total]

lemma gradient_mass (phys : Bool) (v : InputVec b) :
    G.gradient phys ((flatten b).symm v) ≤ 12*‖v‖^2 := by
  let X := G.components phys ((flatten b).symm v)
  have bound : 2*G.gradient phys ((flatten b).symm v) ≤
      2*((∑ s, ‖X (stride G.frame 0 s)‖^2) + ∑ s, ‖X s‖^2) := by
    rw [← G.stride_energy phys _ 0, ← sum_add_distrib, mul_sum]
    exact sum_le_sum fun s _ => (pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le (X (stride G.frame 0 s)) (X s)) 2).trans add_sq_le
  rw [Equiv.sum_comp (stride G.frame 0) (fun s => ‖X s‖^2)] at bound
  have mass : ∑ s, ‖X s‖^2 = 6*‖v‖^2 := G.component_mass phys v
  linarith only [bound, mass]

end Orient.Vib.Pinned.Net
