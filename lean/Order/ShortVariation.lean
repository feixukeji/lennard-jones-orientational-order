import Order.BufferFit
import Order.PhysicalLine
import Order.PinnedElliptic

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q δ c C R : ℝ} {a : Params}
  (G : Net b p y l q)

theorem short_variation (hl : 0 < l) (hd : 0 < δ)
    (geom : ∀ i : G.Sites, closeSite (radius R) p G.ext.layout.lift l G.ext.active i.1 →
      FlatAt G.frame (radius R) i ∧ ∃ θ, Fitted G.frame (radius R) δ i θ)
    (bound : ∀ {Z X : G.Sites → Patch}, Consistent (radius R) Z X →
      Aligned (radius R) l δ Z → ∀ U, c*nearest X ≤ deriv (deriv (pairLine a Z X U R)) 0 ∧
        deriv (deriv (pairLine a Z X U R)) 0 ≤ C*nearest X)
    (phys : Bool) (u v : b.Space) :
    let D := deriv (deriv (pairLine a (G.reference phys) (G.samples phys v) (G.samples phys u) R)) 0
    c*nearest (G.samples phys v) ≤ D ∧ D ≤ C*nearest (G.samples phys v) := by
  have flat := fun i hi => (geom i hi).1
  cases phys
  · have law := intrinsic G.frame hl flat (G.components false v) (G.active false v)
    exact bound law (fun _ _ _ => by rw [idealSites,sub_self,norm_zero]; exact hd.le)
      (G.samples false u)
  choose! θ fit using fun i hi => (geom i hi).2
  have align : Aligned (radius R) l δ (locations G.frame G.ext.active (radius R) θ) := by
    intro i x hx
    rw [locations]
    split
    · rename_i h; exact fit i h x hx
    rw [sub_self,norm_zero]
    exact hd.le
  have law := Pinned.physical G.frame hl flat θ (G.components true v) (G.active true v)
  have cost := bound law align (field G.frame θ (G.components true u))
  rw [line_rotation G.frame hl a (le_refl (radius R)) G.ext.active θ
    (G.components true v) (G.components true u) (G.active true v) (G.active true u),
    energy_rotation] at cost
  exact cost

end Orient.Vib.Pinned.Net
