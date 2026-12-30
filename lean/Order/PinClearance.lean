import Order.PatchTransport
import Order.ExpandFans

noncomputable section
open LJ LJ.Local Finset Real
namespace Orient.Vib.Pinned
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q R : ℝ} {N : ℕ}
  (e : Extension b p y l q)

theorem Extension.clear (hl : 0 < l) (size : (8*N + 5*(10+6*N:ℝ))*l ≤ R)
    (h : ∀ i, ∀ z ∈ b.placed p y, sepDist p z.1 (y i) ≤ R →
      Good l q (lifted b p y) z.1)
    (i : Fin e.layout.free) (hi : closeSite N p e.layout.lift l e.active i)
    {ε : ℝ} (tc : CoverageAt ε q) (hq : q ≤ 1/100)
    {f : Fans e.layout p e.layout.lift l} (g : MovingFrame f)
    (small : ∀ j, (f j).tolerance ≤ q) :
    let u := 10 + 6*(N:ℝ)
    ∃ c : AtRoot p e.layout e.layout.lift l u i, Nonempty (DiscFrame c f) ∧
      ∀ z ∈ disc (p.lift (points (e.layout.placed p e.layout.lift))) (e.layout.lift i) l u,
        ‖triPoint 1 (c.index z) - rotP c.angle (units l (e.layout.lift i) z)‖ ≤ u/ε := by
  intro u
  have hu : 10 ≤ u := le_add_of_nonneg_right (by positivity)
  have deep : i ∉ shallow p e.layout e.layout.lift (5*u*l) := by
    obtain ⟨j, hj, near⟩ := hi
    intro m
    obtain ⟨z, hz, close⟩ := (mem_filter.mp m).2
    have far := e.pin_distance h j hj z hz
    rw [p.sep_symm] at near
    have dist := (p.sep_triangle (e.layout.lift j) (e.layout.lift i) z).trans_lt
      (add_lt_add_of_le_of_lt near close)
    unfold u at dist
    linarith only [far, dist, size]
  have good (j) : Good l q (lifted e.layout p e.layout.lift) (p.wrap (e.layout.lift j)) := by
    rw [lifted, e.same]
    exact e.good j
  have root : e.layout.lift i ∈ lifted e.layout p e.layout.lift := by
    obtain ⟨v, hv⟩ := (wrap_spec p (e.layout.lift i)).2
    rw [hv]
    exact (lift_shift _ _ _ _).mpr (good i).1
  have stars : ∀ z ∈ disc (p.lift (points (e.layout.placed p e.layout.lift)))
      (e.layout.lift i) l (4*u), Good l q (lifted e.layout p e.layout.lift) z := by
    intro z hz
    obtain ⟨j, v, rfl⟩ := free_in_disc hl (by linarith : 0 < u) e.fixed deep hz
    exact good_shift (good j) v
  obtain ⟨c, tight⟩ := tc (p.lift (points (e.layout.placed p e.layout.lift)))
    (e.layout.lift i) l u hl hu root stars
  exact ⟨c, disc_frame hl hu c e.fixed deep f g.labels (fun j => (small j).trans hq), tight⟩

end Orient.Vib.Pinned
