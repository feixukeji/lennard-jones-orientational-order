import Order.SpokeMove

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Pinned
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l u : ℝ} {i : Fin b.free}
    {c : AtRoot p b y l u i} {f : Fans b p y l} (d : DiscFrame c f) (g : MovingFrame f)

theorem disc_path (x : Lattice) (a : Fin 6) (v : Lattice)
    (room : ‖pt x‖ + (hex v:ℝ) ≤ 3/5*u) :
    let z := x + turn a false v
    let e := d.directed x a
    move g v e = d.directed z a ∧ offset g e v = c.atIndex z - c.atIndex x := by
  intro z e
  let r (j : ℕ) := x + turn a false (pointAt v j)
  have first : r 0 = x := by simp [r,start]
  have last : r (hex v) = z := by simp only [r,finish,z]
  have step (j : ℕ) : r (j+1) = r j + eu (a+pathDir v j) := by
    simp only [r,increment,Rec.Fibre.turn_add,Rec.Fibre.turn_eu,add_assoc]
  have inside (j : ℕ) (hj : j ≤ hex v) : ‖pt (r j)‖ ≤ 3/5*u := by
    have len : ‖pt (turn a false (pointAt v j))‖ ≤ (hex v:ℝ) := by
      rw [← symmetry_index,LatticeSymmetry.comm,LinearIsometryEquiv.norm_map]
      exact (reach v j hj).trans (Nat.cast_le.mpr hj)
    unfold r
    rw [pt,triPoint_add]
    exact (norm_add_le _ _).trans ((add_le_add le_rfl len).trans room)
  have nextIn (j : ℕ) (hj : j < hex v) : ‖pt (r j + eu (a+pathDir v j))‖ ≤ 3/5*u := by
    rw [← step]
    exact inside (j+1) hj
  have rotate (t : Lattice) (k : Fin 6) :
      adjust b k (d.directed t a) = d.directed t (a+k) := by
    refine Prod.ext rfl ?_
    change a - d.angle t + k = a + k - d.angle t
    abel
  have follow (j : ℕ) (hj : j ≤ hex v) : steps g v j e = d.directed (r j) a := by
    induction j with
    | zero => rw [first]; rfl
    | succ j ih =>
      have prev := Nat.le_of_succ_le hj
      change f.continueAt g.labels (-pathDir v j)
        (adjust b (pathDir v j) (steps g v j e)) = _
      rw [ih prev,rotate,d.advance g.labels _ (inside j prev) _ _ (nextIn j hj),
        add_neg_cancel_right,step]
  refine ⟨by rw [move,follow _ le_rfl,last],?_⟩
  have each (j) (hj : j ∈ range (hex v)) :
      vector f (adjust b (pathDir v j) (steps g v j e)) =
        c.atIndex (r (j+1)) - c.atIndex (r j) := by
    have lt := mem_range.mp hj
    have opp := d.against _ (inside j lt.le) _ (nextIn j lt)
    rw [follow j lt.le,rotate,vector,f.back_eq g.labels opp,ite_eq_left opp,
      d.step _ (inside j lt.le),step]
  rw [offset,sum_congr rfl each,sum_range_sub (fun j => c.atIndex (r j)),last,first]

end Orient.Vib.Pinned
