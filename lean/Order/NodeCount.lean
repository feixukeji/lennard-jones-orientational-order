import Order.FollowRoute

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib
open Concrete

theorem node_count {b : Record} {p : Period} {y : b.Space} {l u : ℝ}
    {f : Fans b p y l} (g : MovingFrame f) (I : Finset (Fin b.free))
    (c : ∀ i : ↥I, AtRoot p b y l u i.val) (d : ∀ i, DiscFrame (c i) f)
    (v : Lattice) (hv : (hex v:ℝ) ≤ 3/5*u) :
    ∑ i, (f ((d i).node v)).tolerance^2 ≤ 6 * ∑ i, (f i).tolerance^2 := by
  obtain ⟨s, stop, _⟩ := route_steps v
  let path : Route b := ⟨hex v, s, ∅, ∅, 0⟩
  have endpos : path.position path.n = v := stop
  let finish (i : ↥I) := (g.oriented path false).perm path.n ((d i).initial path 0 false)
  have inj : Function.Injective finish := by
    intro i j eq
    have start : (d i).initial path 0 false = (d j).initial path 0 false :=
      ((g.oriented path false).perm path.n).injective eq
    rw [(d i).initial_eq, (d j).initial_eq] at start
    exact Subtype.ext (Prod.mk.inj start).1
  have dest (i : ↥I) : (finish i).1 = (d i).node v := by
    unfold finish
    rw [(d i).follow path 0 false g hv path.n le_rfl, endpos, symmetry_index, Rec.Fibre.turn_id]
    rfl
  calc
    _ ≤ ∑ e : Spoke b, (f e.1).tolerance^2 :=
      sum_le_sum_of_injOn finish inj.injOn (subset_univ _)
        (fun i _ => by rw [dest]) (fun _ _ _ => sq_nonneg _)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_sum]

end Orient.Vib
