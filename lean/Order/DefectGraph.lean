import Order.PatchTransport
import Order.ExpandFans

/-! Two fields over the same enlarged set of complete stars. A value at
a pin is always zero. Intrinsic components use the transported spoke as
the first axis; physical components are in the ambient coordinates. -/
noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q η : ℝ}

structure Net (b : Record) (p : Period) (y : b.Space) (l q : ℝ) where
  ext : Extension b p y l q
  fans : Fans ext.layout p ext.layout.lift l
  frame : MovingFrame fans
  tol : ∀ i, (fans i).tolerance ≤ q

theorem net_exists (count : (b.placed p y).card = b.fixed + b.free)
    (good : ∀ i, Good l q (lifted b p y) (p.wrap (y i)))
    (he : 0 < η) (sep : separated p η (b.placed p y)) : Nonempty (Net b p y l q) := by
  obtain ⟨e⟩ := expand_fans count good
  obtain ⟨f,g,_,h⟩ := e.fans he sep
  exact ⟨⟨e,f,g,h⟩⟩

namespace Net
variable (G : Net b p y l q)

abbrev Sites := Spoke G.ext.layout

def lift (u : b.Space) (i : Fin G.ext.layout.free) :=
  if h : ∃ j, G.ext.map j = i then u h.choose else 0

lemma at_map (u : b.Space) (j) : G.lift u (G.ext.map j) = u j := by
  have h : ∃ i, G.ext.map i = G.ext.map j := ⟨j,rfl⟩
  rw [lift,dite_eq_left h,G.ext.map.injective h.choose_spec]

lemma at_pin (u : b.Space) (i : Fin G.ext.layout.free) (hi : i ∉ G.ext.active) :
    G.lift u i = 0 :=
  dite_eq_right fun h => hi (mem_image.mpr ⟨_,mem_univ _,h.choose_spec⟩)

def axes (phys : Bool) (s : G.Sites) : Plane ≃ₗᵢ[ℝ] Plane :=
  if phys then LinearIsometryEquiv.refl ℝ Plane else (symmetry s.2 false).Q.symm

def components (phys : Bool) (u : b.Space) (s : G.Sites) :=
  G.axes phys s (G.lift u s.1)

lemma active (phys : Bool) (u : b.Space) : Active G.ext.active (G.components phys u) := by
  intro s hs
  rw [components,G.at_pin _ _ hs,map_zero]

def samples (phys : Bool) (u : b.Space) := field G.frame 0 (G.components phys u)
def reference (phys : Bool) : G.Sites → Patch :=
  if phys then offset G.frame else idealSites G.ext.layout l

def diff (phys : Bool) (u : b.Space) (s : G.Sites) (v : Lattice) :=
  edge (G.samples phys u) v s

lemma diff_eq (phys : Bool) (u : b.Space) (s : G.Sites) (v : Lattice) :
    G.diff phys u s v =
      G.components phys u (move G.frame v s) - G.components phys u s := by
  simp [diff,edge,samples,field,turn_zero,move_zero]

lemma components_linear (phys : Bool) (u v : b.Space) (t : ℝ) (s : G.Sites) :
    G.components phys (u+t • v) s = G.components phys u s + t • G.components phys v s := by
  unfold components lift
  split <;> simp

lemma diff_linear (phys : Bool) (u v : b.Space) (t : ℝ) (s : G.Sites) (a : Lattice) :
    G.diff phys (u+t • v) s a = G.diff phys u s a + t • G.diff phys v s a := by
  simp only [diff_eq,components_linear,smul_sub]
  abel

lemma diff_smooth (phys : Bool) (s : G.Sites) (v : Lattice) :
    ContDiff ℝ 6 (fun u => G.diff phys u s v) := by
  have a (i : G.Sites) : ContDiff ℝ 6 (fun u => G.components phys u i) := by
    unfold components lift
    split <;> fun_prop
  simp only [diff_eq]
  exact (a _).sub (a _)

def gradient (phys : Bool) (u : b.Space) := nearest (G.samples phys u) / 6

def short (phys : Bool) (a : Params) (r : ℝ) (u : b.Space) :=
  (∑ v ∈ offsets r, ∑ i, pair a (edge (G.reference phys) v i) (G.diff phys u i v))/2/6

lemma short_line (phys : Bool) (a : Params) (r : ℝ) (u v : b.Space) :
    (fun t : ℝ => G.short phys a r (u+t • v)) = fun t =>
      pairLine a (G.reference phys) (G.samples phys v) (G.samples phys u) r t / 6 := by
  funext t
  simp only [short,diff_linear]
  rfl

end Net
end Orient.Vib.Pinned
