import Order.PhysicalCut

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q r : ℝ} (G : Net b p y l q)

theorem tag_chart (hl : 0 < l) (hq : q ≤ 1/100) (cover : TightCoverage q) (hr : 1 ≤ r)
    (s : G.Sites) (deep : s.1 ∉ shallow p G.ext.layout G.ext.layout.lift (50*r*l)) :
    Function.Injective (fun v : ↥(insert 0 (offsets r)) => offset G.frame s v.val) ∧
    (∀ v ∈ offsets r,
      p.wrap (G.ext.layout.lift s.1 + offset G.frame s v) =
        p.wrap (G.ext.layout.lift (move G.frame v s).1)) ∧
    (∀ z ∈ lifted b p y, z ≠ G.ext.layout.lift s.1 →
      ‖z-G.ext.layout.lift s.1‖ ≤ r*l/4 →
      ∃ v ∈ offsets r, G.ext.layout.lift s.1 + offset G.frame s v = z) := by
  let u := 10*r
  have hu : 10 ≤ u := by unfold u; linarith only [hr]
  have up : 0 < u := by linarith only [hu]
  have depth : s.1 ∉ shallow p G.ext.layout G.ext.layout.lift (5*u*l) := by
    rw [show 5*u*l = 50*r*l by unfold u; ring]
    exact deep
  have good (j) : Good l q (lifted G.ext.layout p G.ext.layout.lift)
      (p.wrap (G.ext.layout.lift j)) := by
    rw [lifted, G.ext.same]
    exact G.ext.good j
  have root : G.ext.layout.lift s.1 ∈ lifted G.ext.layout p G.ext.layout.lift := by
    obtain ⟨v,hv⟩ := (wrap_spec p (G.ext.layout.lift s.1)).2
    rw [hv]
    exact (lift_shift _ _ _ _).mpr (good s.1).1
  have stars : ∀ z ∈ disc (p.lift (points (G.ext.layout.placed p G.ext.layout.lift)))
      (G.ext.layout.lift s.1) l (4*u), Good l q (lifted G.ext.layout p G.ext.layout.lift) z := by
    intro z hz
    obtain ⟨j,v,rfl⟩ := free_in_disc hl up G.ext.fixed depth hz
    exact good_shift (good j) v
  obtain ⟨c,tight⟩ := cover (p.lift (points (G.ext.layout.placed p G.ext.layout.lift)))
    (G.ext.layout.lift s.1) l u hl hu root stars
  obtain ⟨d⟩ := disc_frame hl hu c G.ext.fixed depth G.fans G.frame.labels
    (fun j => (G.tol j).trans hq)
  let a := s.2 + d.angle 0
  let σ := symmetry a false
  have first : d.directed 0 a = s := by simp [DiscFrame.directed, a, d.origin]
  have size (v) (hv : v ∈ insert 0 (offsets r)) : ‖pt v‖ ≤ r := by
    rcases mem_insert.mp hv with rfl | h
    · rw [pt, triPoint_zero, norm_zero]
      exact zero_le_one.trans hr
    exact ((offsets_iff _ _).mp h).2
  have inside (v) (hv : v ∈ insert 0 (offsets r)) : ‖pt (σ.σ v)‖ ≤ 3/5*u := by
    rw [σ.comm, σ.Q.norm_map]
    unfold u
    linarith only [size v hv, hr]
  have path (v) (hv : v ∈ insert 0 (offsets r)) :
      move G.frame v s = d.directed (σ.σ v) a ∧
      G.ext.layout.lift s.1 + offset G.frame s v = c.atIndex (σ.σ v) := by
    have room : ‖pt 0‖ + (hex v:ℝ) ≤ 3/5*u := by
      rw [pt, triPoint_zero, norm_zero, zero_add]
      unfold u
      linarith only [route_length v, size v hv, hr]
    obtain ⟨mv,off⟩ := disc_path d G.frame 0 a v room
    rw [zero_add, first, ← symmetry_index] at mv off
    refine ⟨mv, ?_⟩
    rw [off, chart_origin hl up c, add_sub_cancel]
  have index (v) (hv : v ∈ insert 0 (offsets r)) :
      c.index (G.ext.layout.lift s.1 + offset G.frame s v) = σ.σ v := by
    rw [(path v hv).2]
    exact (c.image (a := σ.σ v) ((inside v hv).trans (by linarith only [up]))).2
  refine ⟨?_, ?_, ?_⟩
  · intro v w eq
    apply Subtype.ext
    apply σ.σ.injective
    change offset G.frame s v.val = offset G.frame s w.val at eq
    rw [← index v.val v.property, ← index w.val w.property, eq]
  · intro v hv
    obtain ⟨mv,off⟩ := path v (mem_insert_of_mem hv)
    rw [off, mv, d.place _ (inside v (mem_insert_of_mem hv)), wrap_add]
    exact p.wrap_of_mem (p.wrap_spec _).1
  intro z hz ne close
  have mem : z ∈ disc (p.lift (points (G.ext.layout.placed p G.ext.layout.lift)))
      (G.ext.layout.lift s.1) l u := by
    refine ⟨by rw [G.ext.same]; exact hz, Metric.mem_closedBall.mpr ?_⟩
    rw [dist_eq_norm]
    unfold u
    linarith only [close, norm_nonneg (z-G.ext.layout.lift s.1)]
  have bound : ‖pt (c.index z)‖ ≤ r := by
    have near : ‖z-G.ext.layout.lift s.1‖/l ≤ r/4 :=
      (div_le_iff₀ hl).mpr (by linarith only [close])
    refine (norm_le_norm_sub_add _ (rotP c.angle (units l (G.ext.layout.lift s.1) z))).trans ?_
    rw [LinearIsometryEquiv.norm_map, unit_norm hl]
    exact (add_le_add (tight z mem) near).trans (by unfold u; linarith only [hr])
  have nz : c.index z ≠ 0 := by
    intro eq
    apply ne
    rw [← c.retrieve mem, eq, chart_origin hl up c]
  let v := σ.σ.symm (c.index z)
  have inv : σ.σ v = c.index z := σ.σ.apply_symm_apply _
  have hv : v ∈ offsets r := by
    refine (offsets_iff _ _).mpr ⟨fun h => nz (by rw [← inv, h, σ.zero]), ?_⟩
    rwa [← inv, σ.comm, σ.Q.norm_map] at bound
  exact ⟨v, hv, (path v (mem_insert_of_mem hv)).2.trans
    ((congrArg c.atIndex inv).trans (c.retrieve mem))⟩

end Orient.Vib.Pinned.Net
