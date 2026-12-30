import Order.TransportRoute
import Order.DiscRoom
import Orient.Rec.Period

/-! Follow a lattice displacement, retaining the original orientation of
the lattice axes. The reverse of an unpaired half-edge is completed by
the identity. Thus every translation is a permutation, including outside
the part of the chart used for nonzero differences. -/
noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l : ℝ}

def pathDir (v : Lattice) := (route_steps v).choose

def pointAt (v : Lattice) (j : ℕ) := ∑ i ∈ range j, eu (pathDir v i)

lemma start (v : Lattice) : pointAt v 0 = 0 := by simp [pointAt]
lemma finish (v : Lattice) : pointAt v (hex v) = v := (route_steps v).choose_spec.1
lemma increment (v : Lattice) (j : ℕ) :
    pointAt v (j+1) = pointAt v j + eu (pathDir v j) := sum_range_succ ..
lemma reach (v : Lattice) (j : ℕ) (h : j ≤ hex v) :
    ‖pt (pointAt v j)‖ ≤ (j:ℝ) := (route_steps v).choose_spec.2 j h

def adjust (b : Record) (k : Fin 6) : Equiv.Perm (Spoke b) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.addRight k)

variable {f : Fans b p y l}

def stride (g : MovingFrame f) (k : Fin 6) : Equiv.Perm (Spoke b) :=
  (adjust b k).trans (f.continueAt g.labels (-k))

def steps (g : MovingFrame f) (v : Lattice) : ℕ → Equiv.Perm (Spoke b)
  | 0 => Equiv.refl _
  | j+1 => (steps g v j).trans (stride g (pathDir v j))

def move (g : MovingFrame f) (v : Lattice) := steps g v (hex v)

lemma move_zero (g : MovingFrame f) (s : Spoke b) : move g 0 s = s := rfl

def vector (f : Fans b p y l) (s : Spoke b) :=
  if f.Opposite s (f.back s) then f.step s else 0

def offset (g : MovingFrame f) (s : Spoke b) (v : Lattice) :=
  ∑ j ∈ range (hex v), vector f (adjust b (pathDir v j) (steps g v j s))

lemma offset_zero (g : MovingFrame f) (s : Spoke b) : offset g s 0 = 0 := by
  simp [offset,show hex (0:Lattice) = 0 by rfl]

end Orient.Vib.Pinned
