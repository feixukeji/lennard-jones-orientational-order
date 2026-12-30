import Order.AxisMean

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

lemma adjust_direction (a : G.Angles) (s : G.Sites) (t : ℝ) :
    Fans.direction (G.adjustAngle a t) s = rotP (-t) (Fans.direction a s) := by
  unfold Fans.direction adjustAngle
  apply (rotP (a s.1+t)).injective
  rw [LinearIsometryEquiv.apply_symm_apply,turn_comp (a s.1) t,← turn_comp t (-t),
    add_neg_cancel,turn_zero,LinearIsometryEquiv.apply_symm_apply]

lemma adjust_rotation (a : G.Angles) (s : G.Sites) (t : ℝ) :
    G.fans.rotation (G.adjustAngle a t) s = G.fans.rotation a s := by
  unfold Fans.rotation
  split
  · have ne : circleMap 0 1 (-t) ≠ 0 := circleMap_ne_center one_ne_zero
    unfold principalTurn
    rw [G.adjust_direction,G.adjust_direction,← map_neg,Rigid.Z_rot,Rigid.Z_rot,
      mul_div_mul_left _ _ ne]
  · rfl

lemma adjust_mean (a : G.Angles) (t : ℝ) :
    G.meanAxis (G.adjustAngle a t) = rotP t (G.meanAxis a) := by
  unfold meanAxis
  rw [map_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← G.local_turn]
  simp only [localAxes,LinearIsometryEquiv.trans_apply,adjustAngle,turn_comp]

end Orient.Vib.Pinned.Net
