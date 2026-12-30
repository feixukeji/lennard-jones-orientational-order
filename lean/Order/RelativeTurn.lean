import Orient.Swap.Stokes

noncomputable section
open LJ LJ.Local Real
open scoped RealInnerProductSpace
namespace Orient.Rec
open Swap

private lemma phase_diff_inner {u v w : Plane} (hw : 0 < ‖w‖)
    (hu : 0 < ⟪w,u⟫) (hv : 0 < ⟪w,v⟫) :
    (phase u v).arg = (phase w v).arg - (phase w u).arg := by
  rw [inner_coord] at hu hv
  exact phase_diff hw hu hv

theorem relative_turn {a b u v w : Plane} (hw : 0 < ‖w‖)
    (ha : 0 < ⟪w,a⟫) (hb : 0 < ⟪w,b⟫) (hu : 0 < ⟪w,u⟫) (hv : 0 < ⟪w,v⟫) :
    (phase u v).arg = (phase a b).arg + ((phase b v).arg - (phase a u).arg) ∧
    (0:Plane) ∉ segment ℝ u v := by
  constructor
  · rw [phase_diff_inner hw hu hv,phase_diff_inner hw ha hb,
      phase_diff_inner hw hb hv,phase_diff_inner hw ha hu]
    ring
  · have half : Convex ℝ {y : Plane | 0 < ⟪w,y⟫} :=
      convex_halfSpace_gt (innerSL ℝ w).toLinearMap.isLinear 0
    intro h
    have pos : 0 < ⟪w,(0:Plane)⟫ := half.segment_subset hu hv h
    simp at pos

theorem outside_half_plane {n : ℕ} {X : Concrete.Patch} {x w : Plane}
    (hn : 0 < n) (hw : 0 < ‖w‖)
    (pos : ∀ v ∈ Concrete.boundary n, 0 < ⟪w,X v-x⟫) :
    ¬Concrete.inside n X x := by
  intro inside
  let f (v : Lattice) := (phase w (X v-x)).arg
  have zero : ∑ v ∈ Concrete.boundary n, (phase (X v-x) (X (Concrete.next v)-x)).arg = 0 :=
    (Finset.sum_congr rfl fun v hv => phase_diff_inner hw (pos v hv)
      (pos _ (next_step hn hv).1)).trans (boundary_sum hn f)
  exact Real.pi_pos.not_ge (inside.2.le.trans_eq zero)

end Orient.Rec
