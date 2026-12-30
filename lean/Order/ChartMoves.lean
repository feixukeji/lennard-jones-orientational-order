import Order.JoinCharts

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete

abbrev Move := Fin 6 × Lattice
def act (m : Move) (v : Lattice) := m.2 + turn m.1 false v
def join (m n : Move) : Move := (m.1+n.1,act m n.2)
def back (m : Move) : Move := (-m.1,-turn (-m.1) false m.2)

theorem act_join (m n : Move) (v : Lattice) : act (join m n) v = act m (act n v) := by
  simp only [join, act, turn_add, turn_turn, add_assoc]

theorem act_zero (v : Lattice) : act 0 v = v := by
  simp [act, turn_id]

theorem back_act (m : Move) (v : Lattice) : act (back m) (act m v) = v := by
  simp only [back, act, turn_add, turn_turn, neg_add_cancel, turn_id, neg_add_cancel_left]

theorem act_back (m : Move) (v : Lattice) : act m (act (back m) v) = v := by
  have e := back_act m (act (back m) v)
  unfold act at e
  exact turn_inj _ (add_left_cancel e)

theorem move_unique {m n : Move} {u v : Lattice} (h : hex (v-u) = 1)
    (hu : act m u = act n u) (hv : act m v = act n v) : m = n := by
  obtain ⟨i,hi⟩ := Rigid.hex_one.mp h
  have step (a : Move) : act a v = act a u + eu (a.1+i) := by
    rw [sub_eq_iff_eq_add'.mp hi, act, act, turn_add, turn_eu, ← add_assoc]
  rw [step, step, hu] at hv
  have rot : m.1 = n.1 := add_right_cancel (eu_inj (add_left_cancel hv))
  unfold act at hu
  rw [rot] at hu
  exact Prod.ext rot (add_right_cancel hu)

end Orient.Rec.Fibre
