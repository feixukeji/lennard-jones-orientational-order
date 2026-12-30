import Order.GraphCore
import Order.LongVariation

noncomputable section
open LJ LJ.Local Finset Real
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

def routed (s : G.Sites) (v : Lattice) :=
  s.1 ∉ shallow p G.ext.layout G.ext.layout.lift (50*‖pt v‖*l)

theorem routed_length (hl : 0 < l) (hq : q ≤ 1/100) (tc : TightCoverage q)
    (phys : Bool) (s : G.Sites) (v : Lattice) (hv : 1 ≤ ‖pt v‖) (hr : G.routed s v) :
    l/2*‖pt v‖ ≤ ‖edge (G.reference phys) v s‖ := by
  rw [edge, G.reference_zero, sub_zero]
  cases phys
  · change l/2*‖pt v‖ ≤ ‖triPoint l v‖
    rw [pt_scale, norm_smul, Real.norm_of_nonneg hl.le]
    exact mul_le_mul_of_nonneg_right (half_le_self hl.le) (norm_nonneg _)
  change l/2*‖pt v‖ ≤ ‖offset G.frame s v‖
  let u := 10 * ‖pt v‖
  have hu : 10 ≤ u := by unfold u; linarith only [hv]
  have up : 0 < u := by linarith only [hu]
  have deep : s.1 ∉ shallow p G.ext.layout G.ext.layout.lift (5*u*l) := by
    rw [show 5*u*l = 50*‖pt v‖*l by unfold u; ring]
    exact hr
  have good (j) : Good l q (lifted G.ext.layout p G.ext.layout.lift)
      (p.wrap (G.ext.layout.lift j)) := by
    rw [lifted, G.ext.same]
    exact G.ext.good j
  have root : G.ext.layout.lift s.1 ∈ lifted G.ext.layout p G.ext.layout.lift := by
    obtain ⟨w, hw⟩ := (wrap_spec p (G.ext.layout.lift s.1)).2
    rw [hw]
    exact (lift_shift _ _ _ _).mpr (good s.1).1
  have stars : ∀ z ∈ disc (p.lift (points (G.ext.layout.placed p G.ext.layout.lift)))
      (G.ext.layout.lift s.1) l (4*u), Good l q (lifted G.ext.layout p G.ext.layout.lift) z := by
    intro z hz
    obtain ⟨j, w, rfl⟩ := free_in_disc hl up G.ext.fixed deep hz
    exact good_shift (good j) w
  obtain ⟨c, tight⟩ := tc (p.lift (points (G.ext.layout.placed p G.ext.layout.lift)))
    (G.ext.layout.lift s.1) l u hl hu root stars
  obtain ⟨d⟩ := disc_frame hl hu c G.ext.fixed deep G.fans G.frame.labels
    (fun j => (G.tol j).trans hq)
  let a := s.2 + d.angle 0
  have first : d.directed 0 a = s := by simp [DiscFrame.directed, a, d.origin]
  have room : ‖pt 0‖ + (hex v : ℝ) ≤ 3/5*u := by
    rw [pt, triPoint_zero, norm_zero, zero_add]
    unfold u
    linarith only [route_length v, hv]
  have off := (disc_path d G.frame 0 a v room).2
  rw [zero_add, first, chart_origin hl up c] at off
  have size : ‖pt (turn a false v)‖ = ‖pt v‖ := by
    rw [← symmetry_index, LatticeSymmetry.comm, LinearIsometryEquiv.norm_map]
  have inside : ‖pt (turn a false v)‖ ≤ 9/10*u := by
    unfold u
    linarith only [size, hv]
  obtain ⟨mem, idx⟩ := c.image inside
  have err := tight _ mem
  rw [idx] at err
  have low := (norm_sub_norm_le _ _).trans err
  rw [LinearIsometryEquiv.norm_map, unit_norm hl, ← off] at low
  change ‖pt (turn a false v)‖ - ‖offset G.frame s v‖ / l ≤ u/1000 at low
  have half : ‖pt v‖ / 2 ≤ ‖offset G.frame s v‖ / l := by
    unfold u at low
    linarith only [low, size, hv]
  linarith only [(le_div_iff₀ hl).mp half]

end Orient.Vib.Pinned.Net
