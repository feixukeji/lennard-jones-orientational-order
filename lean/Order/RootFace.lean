import Order.DiscOrientation
import Order.SquareLoss

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l u : ℝ} {i : Fin b.free}
    {c : AtRoot p b y l u i} {f : Fans b p y l}

def DiscFrame.baseOp (d : DiscFrame c f) (a : Fin b.free → ℝ) : Rigid.Op :=
  (d.axes a 0).symm.toContinuousLinearEquiv.toContinuousLinearMap

def discField (c : AtRoot p b y l u i) : Patch :=
  Rec.Fibre.Mesh.sample c.atIndex l 0 false

theorem discField_apply (c : AtRoot p b y l u i) (v : Lattice) :
    discField c v = l⁻¹ • c.atIndex v := by
  rw [discField, Rec.Fibre.Mesh.sample, Rec.Fibre.turn_id]
  rfl

theorem DiscFrame.root_face (d : DiscFrame c f) (a : Fin b.free → ℝ) (hu : 0 < u) :
    ‖Rec.Fibre.Mesh.face (discField c) 0 - d.baseOp a‖^2 ≤
      16*(f i).frameError (a i) := by
  have hz : ‖pt 0‖ ≤ 3/5*u := by rw [pt, triPoint_zero, norm_zero]; positivity
  let edge (k : Fin 6) := discField c (0+eu k) - discField c 0
  let diff (k : Fin 6) := edge k - d.baseOp a (pt (eu k))
  have single (k : Fin 6) : ‖diff k‖^2 ≤ (f i).frameError (a i) := by
    have step : edge k = l⁻¹ • f.step (d.directed 0 k) := by
      unfold edge
      rw [discField_apply, discField_apply, d.step 0 hz k, smul_sub]
    have back : d.axes a 0 (d.baseOp a (pt (eu k))) = pt (eu k) :=
      (d.axes a 0).apply_symm_apply _
    unfold diff
    rw [step, ← (d.axes a 0).norm_map, map_sub, back, ← d.axes_step a 0 k,
      ← map_sub, LinearIsometryEquiv.norm_map]
    simp only [DiscFrame.directed, d.origin, Fans.direction]
    rw [← (rotP (a i)).norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply]
    exact single_le_sum (f := fun j => ‖(f i).edge (a i) j - Rigid.T (eu j)‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ (k-d.angle 0))
  have basis : Rec.Fibre.Mesh.op (d.baseOp a (pt (eu 0))) (d.baseOp a (pt (eu 1))) =
      d.baseOp a := by
    rw [show pt (eu 0) = Rigid.E from Rigid.unit_eq 0,
      show pt (eu 1) = rot6 Rigid.E from Rigid.unit_eq 1, Rec.Fibre.Mesh.op_basis]
  change ‖Rec.Fibre.Mesh.op (edge 0) (edge 1) - d.baseOp a‖^2 ≤ _
  rw [← basis, ← Rec.Fibre.Mesh.op_sub]
  refine (pow_le_pow_left₀ (norm_nonneg _) (Rec.Fibre.Mesh.op_bound (diff 0) (diff 1)) 2).trans ?_
  linarith only [single 0, single 1, sq_nonneg (‖diff 0‖ - ‖diff 1‖)]

end Orient.Vib
