import Orient.Vib.Gra.Agreement

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib
open Concrete

variable {p : Period} {b : Record} {y : b.Space} {l u : ℝ}

theorem chart_node {i : Fin b.free}
    (c : DiscChart (p.lift (points (b.placed p y))) (y i) l u)
    (f : Fans b p y l) (hl : 0 < l) (hu : 10 ≤ u)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (deep : i ∉ shallow p b y (5*u*l)) {v : Lattice} (hv : ‖pt v‖ ≤ 3/5*u) :
    let D := disc (p.lift (points (b.placed p y))) (y i) l u
    ∃ j : Fin b.free, ∃ s, c.atIndex v = p.wrap (y j) + p.shift s ∧
      (∀ k, (f j).v k + p.shift s ∈ D) := by
  intro D
  have up : 0 < u := by linarith
  obtain ⟨mem, idx⟩ := c.image (a := v) (hv.trans (by linarith))
  have radius : ‖c.atIndex v - y i‖ ≤ 7/10*u*l := by
    have err := c.close _ mem
    rw [idx, norm_sub_rev] at err
    have bound := (norm_le_norm_sub_add _ _).trans (add_le_add err hv)
    rw [LinearIsometryEquiv.norm_map, unit_norm hl] at bound
    exact (div_le_iff₀ hl).mp (bound.trans (by linarith))
  have outer : c.atIndex v ∈ disc (p.lift (points (b.placed p y))) (y i) l (4*u) := by
    refine ⟨mem.1, Metric.mem_closedBall.mpr ?_⟩
    rw [dist_eq_norm]
    linarith only [radius, mul_pos up hl]
  obtain ⟨j, s, eq⟩ := free_in_disc hl up fixed deep outer
  have root := eq.trans (add_comm _ _)
  refine ⟨j, s, root, fun k => ⟨(lift_shift p _ _ s).mpr ((f j).mem k),
    Metric.mem_closedBall.mpr ?_⟩⟩
  have spoke : ‖(f j).v k + p.shift s - c.atIndex v‖ ≤ 13/10*l := by
    rw [root, add_sub_add_right_eq_sub]
    exact ((f j).spoke k).2
  rw [dist_eq_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (c.atIndex v) _).trans ?_
  linarith only [spoke, radius, mul_le_mul_of_nonneg_right hu hl.le, hl]

end Orient.Vib
