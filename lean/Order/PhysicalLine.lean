import Order.PatchTransport

noncomputable section
open LJ LJ.Local Finset Real
namespace Orient.Vib.Pinned
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l : ℝ} {N : ℕ}
  {f : Fans b p y l} (g : MovingFrame f)

theorem energy_rotation (θ : Spoke b → ℝ) (X : Spoke b → Plane) :
    nearest (field g θ X) = nearest (field g 0 X) := by
  simp only [nearest,orbit,grad,edge,field,← map_sub,LinearIsometryEquiv.norm_map]

theorem line_rotation (hl : 0 < l) (a : Params) {s : ℝ} (size : radius s ≤ N)
    (I : Finset (Fin b.free)) (θ : Spoke b → ℝ)
    (X U : Spoke b → Plane) (act : Active I X) (base : Active I U) :
    pairLine a (locations g I N θ) (field g θ X) (field g θ U) s =
      pairLine a (offset g) (field g 0 X) (field g 0 U) s := by
  have invariant (r : ℝ) (z q : Plane) : pair a (rotP r z) (rotP r q) = pair a z q := by
    simp only [pair,← map_smul,← map_add,LinearIsometryEquiv.norm_map]
  funext t
  unfold pairLine
  apply congrArg (fun x : ℝ => x/2)
  refine sum_congr rfl fun v hv => sum_congr rfl fun e _ => ?_
  by_cases near : closeSite N p y l I e.1
  · simp only [edge,locations,ite_eq_left near,offset_zero,map_zero,sub_zero,field,
      Pi.zero_apply,turn_zero,← map_sub,← map_smul,← map_add,invariant]
  have miss : e.1 ∉ I ∧ (move g v e).1 ∉ I := by
    apply not_or.mp
    intro touch
    have bound := covered_hex size ((offsets_iff v s).mp hv).2
    apply near
    refine (both_close g hl I e (v := 0) (Nat.zero_le N) bound ?_).1
    rw [move_zero]
    exact touch.imp id Or.inl
  have zero (z : Plane) : pair a z 0 = 0 := by simp [pair]
  simp only [edge,field,move_zero,act _ miss.1,act _ miss.2,base _ miss.1,base _ miss.2,
    map_zero,sub_zero,smul_zero,add_zero,zero]

end Orient.Vib.Pinned
