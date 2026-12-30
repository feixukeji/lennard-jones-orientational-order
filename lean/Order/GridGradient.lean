import Order.GridFit

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Rec
open Concrete Fibre

theorem grid_gradient {P : Patch} {v : Lattice} {n s : ℕ} {θ l C E : ℝ}
    (hl : 0 < l) (le : l ≤ 1) (hc : 0 < C) (he : 0 ≤ E)
    (hs : 0 < s) (sn : s ≤ n)
    (loss : gridFaces (unitPatch P l) v n (Mesh.loss (Rigid.Q θ)) ≤ 288*C*E) :
    s * ‖(grad P s v).1 - rotP θ !₂[l,0]‖ ≤ √(576*C)*√E := by
  have sub : Mesh.fitsSquare v s (v+Mesh.origin n) (2*n+1) := by
    simp only [Mesh.fitsSquare,Mesh.origin,Prod.fst_add,Prod.snd_add]
    omega
  have sq := (Mesh.grad_loss (unitPatch P l) hs v (Rigid.Q θ)).trans
    ((Mesh.window_loss sub (unitPatch P l) (Rigid.Q θ)).trans loss)
  rw [← mul_pow] at sq
  have idP : P ∘ turn 0 false = P := by funext i; rw [Function.comp_apply,turn_id]
  have mapped : Mesh.mapCols l false (grad P s v) = grad (unitPatch P l) s v := by
    simpa only [idP,unitPatch] using Mesh.grad_map P l 0 false s v
  let D := grad (unitPatch P l) s v - Mesh.cols (Rigid.Q θ)
  have first : (grad P s v).1 - rotP θ !₂[l,0] = l • D.1 := by
    have unit : !₂[l,0] = l • Rigid.E := by apply plane_ext <;> simp [Rigid.E]
    unfold D
    rw [← mapped,unit,map_smul,Prod.fst_sub,smul_sub]
    change _ = l • (l⁻¹ • (grad P s v).1) - l • rotP θ Rigid.E
    rw [smul_inv_smul₀ hl.ne']
  have col : ‖(grad P s v).1 - rotP θ !₂[l,0]‖ ≤ ‖D‖ := by
    rw [first,norm_smul,Real.norm_of_nonneg hl.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) le).trans (le_max_left _ _)
  refine (mul_le_mul_of_nonneg_left col (Nat.cast_nonneg _)).trans ?_
  apply le_of_sq_le_sq (sq.trans ?_) (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt he]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hc.le) he

end Orient.Rec
