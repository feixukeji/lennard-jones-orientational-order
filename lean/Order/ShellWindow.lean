import Order.GridMeasured
import Order.RingPatch
import Order.ShortWalk
import Order.GridOverlap

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Rec
open Concrete Code Fibre

def readZone (R : ℕ) := shell (2*R/3) (13*R/2)

theorem shell_window {r : Run} {j i : ℕ} {p : Period} {X : Cloud} {P : Patch} {c : Plane}
    {b : Record} {B : Book} {γ : ℝ} {z : b.Space}
    (R : Ready r j) (hx : r.admissible j p X) (big : 1024 ≤ r.a.R i)
    (src : Discrete r j B γ p X b) (rel : b.rel p r.a.ε b.lift z)
    (ha : r.a.analytic ≤ 1/1000) (pin : c ∈ b.K) (dom : c ∈ p.domain)
    (h : ringPatch r j p X i c P) (inj : Set.InjOn P {x | ringZone (r.a.R i) x})
    (locality : ∀ x, ringZone (r.a.R i) x → ‖P x-c‖ ≤ p.L/10) :
    ∀ v, readZone (r.a.R i) v → gridMeasured (movingPatch p b P z) (r.spacing j) v (r.a.R i/8)
      (bandError r j p (b.placed p z) (i,c)) := by
  intro v hv
  have zone (w : Lattice) (d : rad (w-v) ≤ r.a.R i/8+2) : ringZone (r.a.R i) w := by
    have lo := rad_dist w (w-v)
    have hi := rad_sum (w-v) v
    rw [sub_sub_cancel] at lo
    rw [sub_add_cancel] at hi
    unfold readZone shell at hv
    unfold ringZone
    omega
  have inside : (gridBox v (r.a.R i/8+1) : Set Lattice) ⊆ {w | ringZone (r.a.R i) w} := by
    intro w hw
    exact zone w (Nat.le_succ_of_le (grid_mem.mp hw))
  refine grid_measured R hx src rel ha pin dom ?_ (inj.mono inside)
    (fun w hw => locality w (inside hw))
  intro w hw
  obtain ⟨m,lo,hi,cy⟩ := h w (inside hw)
  have t := R.frozen hx 0
  refine ⟨m,lo,hi,?_,spokes_of_err t.pos t.lo.le (by linarith only [t.hi,t.small]) cy.2⟩
  intro k
  have d := (Swap.spoke_rad (w-v) k).2.trans (Nat.succ_le_succ (grid_mem.mp hw))
  rw [sub_add_eq_add_sub] at d
  exact (h _ (zone _ d)).1

end Orient.Rec
