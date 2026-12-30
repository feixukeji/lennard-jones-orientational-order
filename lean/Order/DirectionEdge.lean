import Order.TurnAlgebra

noncomputable section
open LJ LJ.Local Real
open scoped RealInnerProductSpace
namespace Orient.Vib.Fans

variable {b : Record} {p : Period} {y : b.Space} {l : ℝ}

theorem direction_edge (f : Fans b p y l) (a : Fin b.free → ℝ) (e : Spoke b) :
    l⁻¹ • f.step e = (1+f.alpha a e) • direction a e +
      f.gamma a e • rotJ (direction a e) := by
  have expand : (f e.1).edge (a e.1) e.2 - Rigid.T (eu e.2) =
      f.alpha a e • Rigid.T (eu e.2) + f.gamma a e • rotJ (Rigid.T (eu e.2)) :=
    unit_expand _ _ (Rigid.unit_norm e.2)
  apply (rotP (a e.1)).injective
  change (f e.1).edge (a e.1) e.2 = _
  rw [map_add, map_smul, map_smul, normal_turn, direction, LinearIsometryEquiv.apply_symm_apply,
    add_smul, one_smul, add_assoc, ← expand, add_sub_cancel]

theorem rotate_direction (f : Fans b p y l) (a : Fin b.free → ℝ) {e e' : Spoke b}
    (lab : Labels (b := b) (p := p) (y := y)) (opp : f.Opposite e e') :
    rotP (f.rotation a e) (direction a e) = -direction a e' := by
  rw [rotation, f.back_eq lab opp, ite_eq_left opp]
  exact (principal_spec (x := direction a e) (y := -direction a e')
    (by simp [direction, Rigid.unit_norm]) (by simp [direction, Rigid.unit_norm])).1

end Orient.Vib.Fans
