import Order.StableCompletionTransport
import Orient.Swap.Loc.MoveInside

/-! Move both endpoints of every edge as well as the point at which
the winding is tested. The changes of angle telescope on the contour. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Swap.Jet.Stable
open Concrete

private lemma move_edge {l : ℝ} {x y a b c d : Plane} (hl : 0 < l)
    (ha : 0.99*l ≤ ‖a-x‖) (hb : 0.99*l ≤ ‖b-x‖) (edge : ‖b-a‖ ≤ 1.01*l)
    (ac : ‖c-a‖ ≤ l/10000) (bd : ‖d-b‖ ≤ l/10000) (xy : ‖y-x‖ ≤ l/10000) :
    x ∉ segment ℝ a b ∧ y ∉ segment ℝ c d ∧
      turnAt y c d = turnAt x a b + (turnAt 0 (b-x) (d-y) - turnAt 0 (a-x) (c-y)) := by
  obtain ⟨m,far,ma,mb⟩ := midpoint_clear hl ha hb edge
  let K := Metric.closedBall (m-x) (0.6*l)
  have out : (0:Plane) ∉ K := by
    intro mem
    exact far.not_ge (by rw [norm_sub_rev]; simpa [dist_eq_norm] using Metric.mem_closedBall.mp mem)
  have mem (v w : Plane) (hv : ‖v-m‖ ≤ 0.51*l) (hw : ‖w-v‖ ≤ l/10000) :
      v-x ∈ K ∧ w-y ∈ K := by
    unfold K
    rw [Metric.mem_closedBall,Metric.mem_closedBall,dist_eq_norm,dist_eq_norm,
      sub_sub_sub_cancel_right]
    exact ⟨by linarith only [hl,hv],
      (norm_sub_le_norm_sub_add_norm_sub _ (v-x) _).trans (by
        rw [sub_sub_sub_cancel_right]
        linarith only [hl,hv,edge_change hw xy])⟩
  have va := mem a c ma ac
  have vb := mem b d mb bd
  have tri (w : Plane) (hw : w ∈ K) : (0:Plane) ∉ convexHull ℝ {a-x,w,d-y} :=
    fun h => out (convexHull_min (insert_subset va.1
      (insert_subset hw (singleton_subset_iff.mpr vb.2))) (convex_closedBall ..) h)
  have avoid (v w t : Plane) (hv : ‖v-m‖ ≤ 0.55*l) (hw : ‖w-m‖ ≤ 0.55*l)
      (ht : ‖t-x‖ ≤ l/10000) : t ∉ segment ℝ v w := by
    intro h
    have near := (convex_closedBall m (0.55*l)).segment_subset
      (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hv))
      (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hw)) h
    have e := Metric.mem_closedBall.mp near
    rw [dist_eq_norm,norm_sub_rev] at e
    linarith only [far,e,hl,ht,norm_sub_le_norm_sub_add_norm_sub m t x]
  refine ⟨avoid a b x (by linarith) (by linarith) (by simp; positivity),
    avoid c d y ((norm_sub_le_norm_sub_add_norm_sub c a m).trans (by linarith))
      ((norm_sub_le_norm_sub_add_norm_sub d b m).trans (by linarith)) xy,?_⟩
  have r := angle_add (tri _ vb.1)
  have t := angle_add (tri _ va.2)
  simp only [turnAt,sub_zero] at r t ⊢
  linarith only [r,t]

private lemma winding_iff {n : ℕ} {l : ℝ} {F W : Patch} {x y : Plane}
    (hn : 0 < n) (hl : 0 < l)
    (sep : ∀ v ∈ Concrete.boundary n, 0.99*l ≤ ‖F v-x‖)
    (edge : ∀ v ∈ Concrete.boundary n, ‖F (Concrete.next v)-F v‖ ≤ 1.01*l)
    (vertices : ∀ v ∈ Concrete.boundary n, ‖W v-F v‖ ≤ l/10000)
    (move : ‖y-x‖ ≤ l/10000) :
    inside n W y ↔ inside n F x := by
  have e (v) (hv : v ∈ Concrete.boundary n) :=
    move_edge hl (sep v hv) (sep _ (next_step hn hv).1) (edge v hv)
      (vertices v hv) (vertices _ (next_step hn hv).1) move
  have eq : (∑ v ∈ Concrete.boundary n, turnAt y (W v) (W (Concrete.next v))) =
      ∑ v ∈ Concrete.boundary n, turnAt x (F v) (F (Concrete.next v)) := by
    conv_rhs => rw [← add_zero (∑ v ∈ Concrete.boundary n, turnAt x (F v) (F (Concrete.next v))),
      ← boundary_sum hn (fun v => turnAt 0 (F v-x) (W v-y)),← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v hv => (e v hv).2.2
  exact ⟨fun h => ⟨fun v hv => (e v hv).1,h.2.trans_eq eq⟩,
    fun h => ⟨fun v hv => (e v hv).2.1,h.2.trans_eq eq.symm⟩⟩

namespace Shift
variable {a : Params} {l : ℕ → ℝ} {j : ℕ} {p : Period} {ν : Channel}
  {A : Cloud} {o : Bool} {F : Patch} {u : Map} {x : Plane}
  (h : Shift a l j p ν A o F u)
include h

lemma inside_iff (hx : x ∈ support p (ν.2.1 ∪ A)) :
    inside (5*a.R j) (carried a j p o u F) (liftMotion p u x) ↔ inside (5*a.R j) F x := by
  by_cases hit : ∃ v ∈ Concrete.boundary (5*a.R j), F v = x
  · obtain ⟨v,hv,rfl⟩ := hit
    rw [← read (p := p) (u := u) (F := F) (boundary_ext o hv)]
    exact iff_of_false (fun g => g.1 v hv (left_mem_segment ..))
      (fun g => g.1 v hv (left_mem_segment ..))
  have hn := h.rp
  refine winding_iff (by omega) h.size.pos ?_ ?_
    (fun v hv => h.close (boundary_ext o hv)) (h.lift_small hx)
  · intro v hv
    have sep := h.distant (band_patch o (boundary_band hv)) hx (fun e => hit ⟨v,hv,e.symm⟩)
    rw [norm_sub_rev]
    linarith only [sep,h.size.pos]
  intro v hv
  obtain ⟨i,e⟩ := next_spoke v
  rw [e]
  linarith only [(h.edge (band_patch o (boundary_band hv)) i).2,h.size.pos]

lemma point_iff {b : Plane × Bits} (hb : b ∈ ν.2.1 ∪ A) :
    inside (5*a.R j) (carried a j p o u F) (liftAt p ν.1 (push p u b).1) ↔
      inside (5*a.R j) F (liftAt p ν.1 b.1) := by
  have hn : 0 < 5*a.R j := by have := h.rp; omega
  have dom := h.dom _ hb
  let x := liftAt p ν.1 b.1
  let y := liftAt p ν.1 (push p u b).1
  have wx : p.wrap x = b.1 := wrap_liftAt _ dom
  have wy : p.wrap y = p.wrap (u b.1) := wrap_liftAt _ (wrap_mem ..)
  constructor
  · intro inside'
    have small : ‖y-ν.1‖ ≤ 36*K₀ a*a.R j := inside_radius hn inside'
      fun _ hv => h.short (boundary_ext o hv)
    have mem : y ∈ support p (Run.move p u (ν.2.1 ∪ A)) :=
      in_support (Finset.mem_image_of_mem _ hb) (wrap_mem ..) _
    rw [liftMotion_support h.dom] at mem
    obtain ⟨w,hw,e⟩ := mem
    have wrap : p.wrap w = b.1 := by
      have eq := congrArg p.wrap e
      rw [liftMotion_wrap,wy] at eq
      exact h.ready ((support_wrap h.dom w).mp hw) (Finset.mem_image_of_mem Prod.fst hb) eq
    have close : ‖w-ν.1‖ ≤ p.L/8 := by
      have d := h.lift_small hw
      rw [e,norm_sub_rev] at d
      linarith only [norm_sub_le_norm_sub_add_norm_sub w y ν.1,d,small,h.long,h.length_le,p.pos]
    have original : x = w := by unfold x; rw [← wrap,End.lift_wrap close]
    change inside (5*a.R j) F x
    rw [original,← h.inside_iff hw,e]
    exact inside'
  intro inside'
  have hx : x ∈ support p (ν.2.1 ∪ A) := in_support hb dom _
  have small : ‖x-ν.1‖ ≤ 35*K₀ a*a.R j := inside_radius hn inside'
    fun _ hv => h.radius (boundary_ext o hv)
  have close : ‖liftMotion p u x-ν.1‖ ≤ p.L/8 :=
    (norm_sub_le_norm_sub_add_norm_sub _ x _).trans
      (by linarith only [small,h.lift_small hx,h.long,h.length_le,p.pos])
  have moved := End.lift_wrap (p := p) close
  rw [liftMotion_wrap,wx] at moved
  change inside _ _ (liftAt p ν.1 (p.wrap (u b.1)))
  rw [moved,h.inside_iff hx]
  exact inside'

end Shift
end Orient.Swap.Jet.Stable
