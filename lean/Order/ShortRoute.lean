import Order.StripRadius
import Orient.Swap.Str.Smooth

noncomputable section
open LJ LJ.Local Finset
open scoped Classical
namespace Orient.Swap.Str
open Concrete

private lemma axis_route {R D : ℕ} {u : Patch} {b : ℝ} (hb : 0 ≤ b)
    (step : ∀ i ∈ Ring R, ∀ j ∈ Ring R, hex (j-i) = 1 → ‖u j-u i‖ ≤ b)
    (p : ℤ → Lattice) (r : ℕ) (radius : ∀ t, rad (p t) = max t.natAbs r)
    (unit : ∀ t, hex (p (t+1)-p t) = 1) {x y : ℤ}
    (mx : p x ∈ Ring R) (my : p y ∈ Ring R) (dist : (y-x).natAbs ≤ D) (small : D ≤ R) :
    ‖u (p y)-u (p x)‖ ≤ (D:ℝ)*b := by
  have inside (t : ℤ) (lo : min x y ≤ t) (hi : t ≤ max x y) : p t ∈ Ring R := by
    rw [annulus_mem,radius] at mx my ⊢
    omega
  have forward (i j : ℤ) (le : i ≤ j) (lo : min x y ≤ i) (hi : j ≤ max x y) :
      ‖u (p j)-u (p i)‖ ≤ ((j-i).natAbs:ℝ)*b := by
    induction j,le using Int.leInduction with
    | base => simp
    | succ j hj ih =>
      have prev := ih (by omega)
      have last := step _ (inside j (lo.trans hj) (by omega)) _
        (inside (j+1) (by omega) hi) (unit j)
      refine (norm_sub_le_norm_sub_add_norm_sub _ (u (p j)) _).trans ?_
      rw [show (j+1-i).natAbs = (j-i).natAbs+1 by omega,Nat.cast_add,Nat.cast_one,
        add_mul,one_mul,add_comm _ b]
      exact add_le_add last prev
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr dist) hb)
  rcases le_total x y with le|le
  · exact forward x y le (min_le_left ..) (le_max_right ..)
  rw [norm_sub_rev,show (y-x).natAbs = (x-y).natAbs by omega]
  exact forward y x le (min_le_right ..) (le_max_left ..)

theorem short_route {R : ℕ} {u : Patch} {b : ℝ} (hb : 0 ≤ b)
    (step : ∀ i ∈ Ring R, ∀ j ∈ Ring R, hex (j-i) = 1 → ‖u j-u i‖ ≤ b)
    {v w : Lattice} (mv : v ∈ Ring R) (mw : w ∈ Ring R) (close : rad (w-v) ≤ R) :
    ‖u w-u v‖ ≤ 2*(rad (w-v):ℝ)*b := by
  have corner : (v.1,w.2) ∈ Ring R ∨ (w.1,v.2) ∈ Ring R := by
    simp only [Ring,annulus_mem,rad] at mv mw ⊢
    omega
  have row (y : ℤ) (a : (v.1,y) ∈ Ring R) (c : (w.1,y) ∈ Ring R) :
      ‖u (w.1,y)-u (v.1,y)‖ ≤ (rad (w-v):ℝ)*b :=
    axis_route hb step (fun t => (t,y)) y.natAbs (fun _ => rfl)
      (by intro t; simp [hex,rad]) a c (le_max_left _ _) close
  have col (x : ℤ) (a : (x,v.2) ∈ Ring R) (c : (x,w.2) ∈ Ring R) :
      ‖u (x,w.2)-u (x,v.2)‖ ≤ (rad (w-v):ℝ)*b :=
    axis_route hb step (fun t => (x,t)) x.natAbs (fun _ => max_comm ..)
      (by intro t; simp [hex,rad]) a c (le_max_right _ _) close
  rw [two_mul,add_mul]
  rcases corner with m|m
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (u (v.1,w.2)) _).trans
      (add_le_add (row _ m mw) (col _ mv m))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (u (w.1,v.2)) _).trans
    (add_le_add (col _ m mw) (row _ mv m))

end Orient.Swap.Str
