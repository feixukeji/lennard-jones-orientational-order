import Order.DiscFrame
import Order.TurnSymmetry
import Order.RouteGeometry

/-! Follow either orientation of a path in a physical chart. The turns
select permutations of the full set of directed spokes. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l u : ℝ} {i : Fin b.free}
    {c : AtRoot p b y l u i} {f : Fans b p y l}

namespace Route
variable (v : Route b)

def position (j : ℕ) := ∑ m ∈ range j, eu (v.spoke m)

def change (s : Bool) (j : ℕ) := if s then -MovingFrame.turn v j else MovingFrame.turn v j

lemma next (a : Fin 6) (s : Bool) (j : ℕ) :
    (symmetry a s).σ (v.position (j+1)) =
      (symmetry a s).σ (v.position j) + eu (indexDir a s (v.spoke j)) := by
  simp only [symmetry_index,position,sum_range_succ,Rec.Fibre.turn_add,
    Rec.Fibre.Mesh.eu_turn,indexDir]

lemma bump (a : Fin 6) (s : Bool) (j : ℕ) :
    indexDir a s (v.spoke j) + v.change s j = indexDir a s (v.spoke (j+1)) := by
  cases s <;> simp only [indexDir,change,MovingFrame.turn,Bool.false_eq_true,↓reduceIte] <;> abel

lemma bound (j : ℕ) : ‖pt (v.position j)‖ ≤ (j:ℝ) := by
  induction j with
  | zero => simp [position,pt,triPoint_zero]
  | succ j ih =>
    rw [position,sum_range_succ,pt,triPoint_add,Nat.cast_succ]
    exact (norm_add_le _ _).trans (add_le_add ih (Rigid.unit_norm _).le)

lemma sum_steps (j : ℕ) :
    ∑ m ∈ range j, pt (eu (v.spoke m)) = pt (v.position j) := by
  induction j with
  | zero => simp [position,pt,triPoint_zero]
  | succ j ih => rw [sum_range_succ,ih,position,position,sum_range_succ,pt,triPoint_add]

end Route

namespace MovingFrame

def oriented (g : MovingFrame f) (v : Route b) (s : Bool) : PathData (Spoke b) where
  n := v.n
  d j := pt (eu (v.spoke j))
  unit _ _ := Rigid.unit_norm _
  α := f.alpha g.angle
  γ e := signed s (f.gamma g.angle e)
  ω e := signed s (g.twist e)
  perm := f.walk g.labels (v.change s)

lemma positive_path (g : MovingFrame f) (v : Route b) :
    g.oriented v false = g.path v := rfl

lemma negative_path (g : MovingFrame f) (v : Route b) :
    g.oriented v true = (g.path v).mirror (g.reverse v) := rfl

end MovingFrame

namespace DiscFrame
variable (d : DiscFrame c f) (v : Route b) (a : Fin 6) (s : Bool)

def initial : Spoke b := d.directed 0 (indexDir a s (v.spoke 0))

lemma initial_eq :
    d.initial v a s = (i,indexDir a s (v.spoke 0) - d.angle 0) := by
  simp [initial,directed,d.origin]

lemma inside (len : (v.n:ℝ) ≤ 3/5*u) (j : ℕ) (hj : j ≤ v.n) :
    ‖pt ((symmetry a s).σ (v.position j))‖ ≤ 3/5*u := by
  rw [LatticeSymmetry.comm,LinearIsometryEquiv.norm_map]
  exact (v.bound _).trans ((Nat.cast_le.mpr hj).trans len)

lemma follow (g : MovingFrame f) (len : (v.n:ℝ) ≤ 3/5*u) (j : ℕ) (hj : j ≤ v.n) :
    (g.oriented v s).perm j (d.initial v a s) =
      d.directed ((symmetry a s).σ (v.position j)) (indexDir a s (v.spoke j)) := by
  induction j with
  | zero =>
    rw [show v.position 0 = 0 by simp [Route.position],LatticeSymmetry.zero]
    rfl
  | succ j ih =>
    have prev := Nat.le_of_succ_le hj
    have h := inside v a s len (j+1) hj
    rw [v.next a s] at h
    change f.continueAt g.labels (v.change s j)
      ((g.oriented v s).perm j (d.initial v a s)) = _
    rw [ih prev,d.advance g.labels _ (inside v a s len j prev) _ _ h,v.bump,v.next]

end DiscFrame
end Orient.Vib
