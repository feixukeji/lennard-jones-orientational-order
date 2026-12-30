import Order.DiscFrame

noncomputable section
open LJ LJ.Local Real Finset Filter
namespace Orient.Vib
open Concrete

theorem crop_chart {S : Config} {z : Plane} {l u v : ℝ} (hl : 0 < l) (hv : 0 < v)
    (le : v ≤ u) (size : u ≤ 20*v) (c : DiscChart S z l u)
    (tight : ∀ x ∈ disc S z l u, ‖triPoint 1 (c.index x)-LJ.Local.rotP c.angle (units l z x)‖
      ≤ u/1000) :
    ∃ d : DiscChart S z l v, d.index = c.index ∧
      ∀ i, ‖pt i‖ ≤ 9/10*v → d.atIndex i = c.atIndex i := by
  have sub : disc S z l v ⊆ disc S z l u := fun _ hx =>
    ⟨hx.1, Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right le hl.le) hx.2⟩
  have fill (i : Lattice) (hi : ‖triPoint 1 i‖ ≤ 9/10*v) :
      i ∈ c.index '' disc S z l v := by
    obtain ⟨x, hx, ex⟩ := c.fill i (by linarith only [hi, le])
    refine ⟨x, ⟨hx.1, Metric.mem_closedBall.mpr ?_⟩, ex⟩
    rw [dist_eq_norm, ← div_le_iff₀ hl, ← unit_norm hl]
    have d := norm_le_norm_sub_add (LJ.Local.rotP c.angle (units l z x)) (triPoint 1 (c.index x))
    rw [LinearIsometryEquiv.norm_map, norm_sub_rev] at d
    rw [← ex] at hi
    linarith only [d, tight x hx, hi, size, hv]
  let d : DiscChart S z l v :=
    ⟨c.index, c.angle, c.root, c.inj.mono sub,
      fun x hx => (tight x (sub hx)).trans (by linarith only [size, hv]), fill,
      fun x hx y hy => c.edges x (sub hx) y (sub hy),
      fun x hx y hy w hw => c.ccw x (sub hx) y (sub hy) w (sub hw)⟩
  refine ⟨d, rfl, fun i hi => ?_⟩
  obtain ⟨x, hx, ex⟩ := fill i hi
  rw [← ex]
  exact (d.retrieve hx).trans (c.retrieve (sub hx)).symm

theorem tight_range (w : Window) : ∀ᶠ a in table w, TightCoverage a.analytic := by
  obtain ⟨q, hq, charts⟩ := tight_coverage Rigid.charts
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  filter_upwards [knobs_large (by decide : 2 < 26) q⁻¹] with h hh
  have hp := (inv_pos.mpr hq).trans hh
  exact .of_forall fun _ _ _ => charts (h 2)⁻¹ (inv_pos.mpr hp) ((inv_le_comm₀ hp hq).mpr hh.le)

end Orient.Vib
