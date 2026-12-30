import Order.GridBoundary
import Order.RelativeTurn
import Order.EdgeHalfPlane

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete Swap Swap.Str

lemma wind_compare {n : ℕ} {l θ : ℝ} {W : Patch} {u : Lattice}
    (hn : 0 < n) (hl : 0 < l) (ne : rad u ≠ n)
    (close : ∀ v ∈ Concrete.boundary n, ‖W v-W u-rotP θ (triPoint l (v-u))‖ ≤
      0.05*‖squareSite l (v-u)‖) :
    let f := fun v => rotP θ (squareSite l v)
    (∀ v ∈ Concrete.boundary n, W u ∉ segment ℝ (W v) (W (Concrete.next v))) ∧
      ∑ v ∈ Concrete.boundary n, turnAt (W u) (W v) (W (Concrete.next v)) =
        ∑ v ∈ Concrete.boundary n, turnAt (f u) (f v) (f (Concrete.next v)) := by
  intro f
  let X := fun v => f v-f u
  let Y := fun v => W v-W u
  let g := fun v => (phase (X v) (Y v)).arg
  have sep (v) (hv : v ∈ Concrete.boundary n) : l ≤ ‖X v‖ := by
    unfold X f
    rw [← map_sub,LinearIsometryEquiv.norm_map,grid_sub]
    exact grid_lower hl (sub_ne_zero.mpr (by rintro rfl; exact ne (boundary_iff.mp hv)))
  have length (v) : ‖X v-X (Concrete.next v)‖ ≤ l := by
    unfold X f
    rw [sub_sub_sub_cancel_right,← map_sub,LinearIsometryEquiv.norm_map]
    exact grid_step hl v
  have edge (v) (hv : v ∈ Concrete.boundary n) :
      turnAt (W u) (W v) (W (Concrete.next v)) =
        turnAt (f u) (f v) (f (Concrete.next v)) + (g (Concrete.next v)-g v) ∧
      (0:Plane) ∉ segment ℝ (Y v) (Y (Concrete.next v)) := by
    have ht := (next_step hn hv).1
    obtain ⟨w,a,b,c,d⟩ := edge_half_plane hl (sep v hv) (sep _ ht) (length v)
      (grid_close (close v hv)) (grid_close (close _ ht))
    exact relative_turn w a b c d
  constructor
  · intro v hv
    rintro ⟨a,b,ha,hb,ab,eq⟩
    apply (edge v hv).2
    refine ⟨a,b,ha,hb,ab,?_⟩
    unfold Y
    rw [smul_sub,smul_sub,sub_add_sub_comm,eq,← add_smul,ab,one_smul,sub_self]
  rw [sum_congr rfl (fun v hv => (edge v hv).1),sum_add_distrib,boundary_sum hn g,add_zero]

theorem deformed_wind {n : ℕ} {l θ : ℝ} {W : Patch} {u : Lattice}
    (hn : 0 < n) (hl : 0 < l)
    (close : ∀ v ∈ Concrete.boundary n, ‖W v-W u-rotP θ (triPoint l (v-u))‖ ≤
      0.05*‖squareSite l (v-u)‖) : inside n W (W u) ↔ rad u < n := by
  rcases lt_trichotomy (rad u) n with h|h|h
  · have e := wind_compare hn hl h.ne close
    exact iff_of_true ⟨e.1,(square_inside hn hl θ h).2.trans_eq e.2.symm⟩ h
  · exact iff_of_false (fun mem => mem.1 u (boundary_iff.mpr h) (left_mem_segment ..))
      (not_lt.mpr h.ge)
  have e := wind_compare hn hl h.ne' close
  obtain ⟨w,hw,p⟩ := grid_separate h hl θ
  let f := fun v => rotP θ (squareSite l v)
  have q (v) (hv : v ∈ Concrete.boundary n) : 0 < (phase w (f v-f u)).re := by
    have t := p v hv
    rw [inner_coord] at t
    exact t
  have zero : ∑ v ∈ Concrete.boundary n, turnAt (f u) (f v) (f (Concrete.next v)) = 0 :=
    (sum_congr rfl fun v hv => phase_diff hw (q v hv) (q _ (next_step hn hv).1)).trans
      (boundary_sum hn fun v => (phase w (f v-f u)).arg)
  exact iff_of_false (fun m => Real.pi_pos.not_ge (m.2.le.trans_eq (e.2.trans zero))) (not_lt.mpr h.le)

end Orient.Rec
