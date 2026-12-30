import LJLocal.GibbsCore
open MeasureTheory Filter Set
open scoped ENNReal

namespace LJ.Local

open LJ
lemma norm_le_of_square {L : ℝ} {x : Plane} (hx : x ∈ square 0 L) : ‖x‖ ≤ 2 * L :=
  mem_closedBall_zero_iff.mp (square_subset_ball_zero L hx)

end LJ.Local
