import Order.GraphLongList

noncomputable section
open LJ LJ.Local Finset
namespace Orient.Vib.Pinned
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l : ℝ} {f : Fans b p y l}
    (g : MovingFrame f)

lemma stride_turn (h j : Fin 6) (s : Spoke b) :
    stride g j (adjust b h s) = adjust b h (stride g (h+j) s) := by
  have combine : adjust b j (adjust b h s) = adjust b (h+j) s := by
    change (s.1,s.2+h+j) = (s.1,s.2+(h+j))
    rw [add_assoc]
  simp only [stride,Equiv.trans_apply,combine]
  let t := f.back (adjust b (h+j) s)
  refine Prod.ext rfl ?_
  change t.2 + (3 + -j) = t.2 + (3 + -(h+j)) + h
  abel

lemma follow_turn {N : ℕ} {s : Spoke b} (flat : FlatAt g N s)
    (h : Fin 6) (x v : Lattice) (room : hex x + hex v ≤ N) :
    move g v (adjust b h (move g x s)) =
      adjust b h (move g (x+turn h false v) s) := by
  have upper (j : ℕ) : hex (pointAt v j) ≤ j := by
    induction j with
    | zero => rw [start]; exact le_rfl
    | succ j ih =>
      rw [increment]
      exact (Rec.Fibre.hex_add _ _).trans
        (Nat.add_le_add ih (Rigid.hex_one.mpr ⟨pathDir v j,rfl⟩).le)
  let r (j : ℕ) := x + turn h false (pointAt v j)
  have inside (j : ℕ) (hj : j ≤ hex v) : hex (r j) ≤ N := by
    refine (Rec.Fibre.hex_add x (turn h false (pointAt v j))).trans ?_
    rw [Rec.Fibre.turn_hex]
    exact (Nat.add_le_add_left ((upper j).trans hj) _).trans room
  have follow (j : ℕ) (hj : j ≤ hex v) :
      steps g v j (adjust b h (move g x s)) = adjust b h (move g (r j) s) := by
    induction j with
    | zero =>
      rw [show r 0 = x by simp [r,start]]
      rfl
    | succ j ih =>
      have prev := Nat.le_of_succ_le hj
      have step := (flat (r j) (r (j+1)) (inside j prev) (inside (j+1) hj)).1
      have delta : r (j+1) - r j = eu (h+pathDir v j) := by
        simp only [r,increment,Rec.Fibre.turn_add,Rec.Fibre.turn_eu,← add_assoc,
          add_sub_cancel_left]
      rw [delta,stride_single] at step
      rw [steps,Equiv.trans_apply,ih prev,stride_turn,step]
  rw [move,follow _ le_rfl,show r (hex v) = x+turn h false v by simp only [r,finish]]

end Orient.Vib.Pinned
