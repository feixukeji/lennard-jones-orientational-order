import Order.GraphCore
import Order.StrideBudget

/-! Local energy on a site is the sum over its outgoing edges, with
the endpoint components expressed using the same first spoke. -/
noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

def outgoing (phys : Bool) (u : b.Space) (i : Fin G.ext.layout.free) :=
  ∑ k : Fin 6, ‖G.components phys u (stride G.frame 0 (i,k)) - G.components phys u (i,k)‖^2

lemma outgoing_nn (phys : Bool) (u : b.Space) (i : Fin G.ext.layout.free) :
    0 ≤ G.outgoing phys u i := sum_nonneg fun _ _ => sq_nonneg _

lemma outgoing_sum (phys : Bool) (u : b.Space) :
    ∑ i, G.outgoing phys u i = 2*G.gradient phys u := by
  rw [← G.stride_energy phys u 0,Fintype.sum_prod_type]
  rfl

lemma outgoing_edge (phys : Bool) (u : b.Space) (i : Fin G.ext.layout.free) (k : Fin 6) :
    (‖G.lift u i‖ - ‖G.lift u (G.fans.back (i,k)).1‖)^2 ≤ G.outgoing phys u i := by
  let s : G.Sites := (i,k)
  have fst : (stride G.frame 0 s).1 = (G.fans.back s).1 := by
    have eq : adjust G.ext.layout 0 s = s := by
      change (s.1,s.2+0) = s
      rw [add_zero]
    rw [stride,Equiv.trans_apply,eq]
    rfl
  have lengths (j : G.Sites) : ‖G.components phys u j‖ = ‖G.lift u j.1‖ :=
    (G.axes phys j).norm_map _
  refine le_trans ?_ (single_le_sum (f := fun j =>
    ‖G.components phys u (stride G.frame 0 (i,j)) - G.components phys u (i,j)‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ k))
  have bound := abs_norm_sub_norm_le (G.components phys u (stride G.frame 0 s))
    (G.components phys u s)
  rw [lengths,lengths,fst,abs_sub_comm] at bound
  exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) bound 2)

def nearEnergy (phys : Bool) (u : b.Space) (z : Plane) (D : ℝ) :=
  ∑ i, if sepDist p (G.ext.layout.lift i) z < D then G.outgoing phys u i else 0

lemma nearEnergy_nn (phys : Bool) (u : b.Space) (z : Plane) (D : ℝ) :
    0 ≤ G.nearEnergy phys u z D :=
  sum_nonneg fun i _ => by split; exact G.outgoing_nn _ _ _; exact le_rfl

end Orient.Vib.Pinned.Net
