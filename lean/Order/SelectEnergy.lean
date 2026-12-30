import Order.GraphDrive

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

lemma select_energy (w : InputVec b) (J : Finset G.Sites) (S : Finset Lattice)
    (v : G.Sites → Lattice) (pick : ∀ i ∈ J, v i ∈ S) :
    ∑ i ∈ J, ‖G.sampleMap false i (v i) w‖^2 ≤ 24*S.card*‖w‖^2 := by
  let X := G.components false ((flatten b).symm w)
  have mass : ∑ i, ‖X i‖^2 = 6*‖w‖^2 := G.component_mass false w
  calc
    _ ≤ ∑ i ∈ J, ∑ u ∈ S, ‖G.sampleMap false i u w‖^2 := by
      refine sum_le_sum fun i hi => ?_
      exact single_le_sum (f := fun u => ‖G.sampleMap false i u w‖^2)
        (fun _ _ => sq_nonneg _) (pick i hi)
    _ ≤ ∑ _u ∈ S, 24*‖w‖^2 := by
      rw [sum_comm]
      refine sum_le_sum fun u _ => ?_
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun _ _ _ => sq_nonneg _)).trans ?_
      calc
        _ ≤ ∑ i, 2*(‖X (move G.frame u i)‖^2 + ‖X i‖^2) := by
          refine sum_le_sum fun i _ => ?_
          change ‖G.diff false ((flatten b).symm w) i u‖^2 ≤ _
          rw [G.diff_eq]
          exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans add_sq_le
        _ = _ := by
          rw [← mul_sum, sum_add_distrib, Equiv.sum_comp (move G.frame u) (fun i => ‖X i‖^2), mass]
          ring
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end Orient.Vib.Pinned.Net
