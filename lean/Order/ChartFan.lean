import Orient.Rec.Fibre.Slice
import Orient.Vib.Gra.Agreement

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib
open Concrete

variable {p : Period} {b : Record} {y : b.Space} {l u : ℝ}

theorem chart_fan {z : Plane} (c : DiscChart (p.lift (points (b.placed p y))) z l u)
    (f : Fans b p y l) (hl : 0 < l) {v : Lattice} (j : Fin b.free) (s : Lattice)
    (root : p.wrap (y j) + p.shift s ∈ disc (p.lift (points (b.placed p y))) z l u)
    (atv : c.index (p.wrap (y j) + p.shift s) = v)
    (small : (f j).tolerance ≤ 1/100)
    (all : ∀ k, (f j).v k + p.shift s ∈ disc (p.lift (points (b.placed p y))) z l u) :
    ∃ a : Fin 6, ∀ k, c.index ((f j).v k + p.shift s) = v + eu (a+k) := by
  have shift {x w : Plane} (h : near l x w) : near l (x+p.shift s) (w+p.shift s) :=
    ⟨fun e => h.1 (add_right_cancel e), by rw [add_sub_add_right_eq_sub]; exact h.2⟩
  have spoke (k) := shift ((f j).spoke k)
  choose d hd using fun k => Rigid.hex_one.mp ((c.edges _ root _ (all k)).mp (spoke k))
  have step (k) : d (k+1) = d k + 1 := by
    have edge := shift (((f j).adjacent hl small k (k+1)).mpr (Or.inl rfl))
    have turn := c.ccw _ root _ (all k) _ (all (k+1)) (spoke k) (spoke (k+1)) edge (by
      rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
      exact (f j).ccw k)
    rw [hd, hd] at turn
    apply Rec.Fibre.next_index _ _ _ turn
    rw [← hd, ← hd, sub_sub_sub_cancel_right]
    exact (c.edges _ (all k) _ (all (k+1))).mp edge
  have rot (k) : d k = d 0 + k := by
    have h1 : d 1 = d 0 + 1 := step 0
    have h2 : d 2 = d 1 + 1 := step 1
    have h3 : d 3 = d 2 + 1 := step 2
    have h4 : d 4 = d 3 + 1 := step 3
    have h5 : d 5 = d 4 + 1 := step 4
    fin_cases k <;> norm_num <;> omega
  refine ⟨d 0, fun k => ?_⟩
  rw [← rot k, ← atv]
  exact sub_eq_iff_eq_add'.mp (hd k)

end Orient.Vib
