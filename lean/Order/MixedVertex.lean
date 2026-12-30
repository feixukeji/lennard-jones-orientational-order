import Order.GridScale

noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q B : Cell} {z : Plane}

private lemma meet_norm (u : meets p Q z) :
    ‖liftAt p (ctr p Q) z - ctr p Q‖ ≤ width p Q := by
  unfold meets at u
  exact (norm_gauge p _).trans (by linarith)

theorem meet_distance (u : meets p Q z) (v : meets p B z) :
    sepDist p (ctr p Q) (ctr p B) ≤ width p Q + width p B := by
  have d (T : Cell) (t : meets p T z) : sepDist p z (ctr p T) ≤ width p T := by
    obtain ⟨i,hi⟩ := lift_period p (ctr p T) z
    rw [← p.sep_shift z (ctr p T) i 0,p.shift_zero,add_zero,← hi]
    exact (p.sep_le_norm _ _).trans (meet_norm t)
  refine (p.sep_triangle _ z _).trans ?_
  rw [p.sep_symm (ctr p Q) z]
  exact add_le_add (d Q u) (d B v)

theorem mixed_size (R : Ready r j) (hx : r.admissible j p X)
    (m : Q ∈ vertices r j p X) (b : B ∈ leaves r.a (r.a.M j) p (fixed r j p X))
    (ne : B ∉ vertices r j p X) (u : meets p Q z) (v : meets p B z) :
    side (r.a.M j) Q ≤ 2*Code.threshold r.a := by
  have small : side (r.a.M j) B < Code.threshold r.a := by
    by_contra! large
    obtain ⟨x,mx,dx⟩ := dense_leaf R hx m ((meet_norm u).trans (by linarith [width_pos p Q]))
    -- Translate the site by the same period that takes the lift in Q to the lift in B.
    obtain ⟨i,hi⟩ := lift_period p (ctr p Q) z
    obtain ⟨k,hk⟩ := lift_period p (ctr p B) z
    let y := x - p.shift (i-k)
    have diff : y - liftAt p (ctr p B) z = x - liftAt p (ctr p Q) z := by
      unfold y
      rw [p.shift_sub,hk,hi]
      abel
    have wide : 10000*r.spacing j ≤ width p B := by
      rw [show width p B = _ from (side_eq hx.1 B).symm]
      exact mul_le_mul_of_nonneg_right (R.threshold.trans large) (spacing_pos hx).le
    have inside : inner p B y := by
      refine (gauge_tri p y (liftAt p (ctr p B) z) (ctr p B)).trans ?_
      rw [diff]
      exact (add_le_add (gauge_bound p _) v).trans (by linarith [spacing_pos hx])
    exact ne (Finset.mem_filter.mpr
      ⟨b,large,y,inner_local inside (shifted_support mx.1 (i-k))⟩)
  refine (comparable_sides hx (vertex_reg m) b ?_).trans
    (mul_le_mul_of_nonneg_left small.le (by norm_num))
  exact (meet_distance v u).trans (le_mul_of_one_le_left
    (add_nonneg (width_pos p B).le (width_pos p Q).le) (by norm_num))

end Orient.Rec.Fibre
