import Order.GridScale

noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q B : Cell} {x y : Plane}
  {i k : Lattice}

theorem candidate_contact (hx : r.admissible j p X) (pr : Predictions r j p X)
    (hs : prec r.a ≤ 1/1000) (q : Q ∈ vertices r j p X) (b : B ∈ vertices r j p X)
    (a : (i,x) ∈ candidates r j p X Q) (c : (k,y) ∈ candidates r j p X B)
    (eq : p.wrap x = p.wrap y) :
    gauge p (liftAt p (ctr p Q) (ctr p B)-ctr p Q) ≤ (width p Q+width p B)/2 := by
  let z := liftAt p (ctr p Q) (ctr p B) - ctr p Q
  have rough : gauge p z ≤ 0.58 * (width p Q + width p B) := by
    obtain ⟨m, hm⟩ := (p.wrap_spec x).2
    obtain ⟨n, hn⟩ := (p.wrap_spec y).2
    have shift : y + p.shift (m - n) = x := by
      refine Eq.trans ?_ hm.symm
      rw [hn, p.shift_sub, eq]
      abel
    refine (nearest p (ctr p B) (ctr p Q) (m - n)).trans ?_
    have tri := gauge_tri p (ctr p B + p.shift (m - n)) (y + p.shift (m - n)) (ctr p Q)
    rw [add_sub_add_right_eq_sub, shift, gauge_rev p (ctr p B) y] at tri
    linarith only [tri, candidate_gauge hx pr hs q a, candidate_gauge hx pr hs b c]
  let l := max Q.1 B.1
  have lq : Q.1 ≤ l := le_max_left _ _
  have lb : B.1 ≤ l := le_max_right _ _
  let s := (span l Q : ℤ) + span l B
  -- On the finer grid one span is one and the other is at most two.
  have small : (s : ℝ) ≤ 3 := by
    have ratio {A D : Cell} (ha : A.1 ≤ l) (hd : D.1 ≤ l)
        (h : side (r.a.M j) A ≤ 2 * side (r.a.M j) D) :
        (span l A : ℝ) ≤ 2 * (span l D : ℝ) := by
      have w := mul_le_mul_of_nonneg_right h (spacing_pos hx).le
      rw [mul_assoc, side_eq hx.1, side_eq hx.1] at w
      apply le_of_mul_le_mul_right _ (div_pos p.pos (by positivity : (0 : ℝ) < 2^l))
      rw [mul_assoc, span_width p ha, span_width p hd]
      exact w
    have near := (Finset.mem_filter.mp (near_centres hx pr hs q b a c eq)).2
    unfold s
    push_cast
    rcases le_total Q.1 B.1 with h | h
    · rw [p.sep_symm, add_comm (width p Q)] at near
      have one : (span l B : ℝ) = 1 := by simp [span, l, max_eq_right h]
      linarith only [one, ratio lq lb (comparable_sides hx (vertex_reg q) (vertex_reg b).1 near)]
    · have one : (span l Q : ℝ) = 1 := by simp [span, l, max_eq_left h]
      linarith only [one, ratio lb lq (comparable_sides hx (vertex_reg b) (vertex_reg q).1 near)]
  let d := p.L / 2^l / 2
  have dp : 0 < d := half_pos (div_pos p.pos (by positivity))
  have scale : (s : ℝ) * d = (width p Q + width p B) / 2 := by
    unfold s d
    push_cast
    rw [← span_width p lq, ← span_width p lb]
    ring
  obtain ⟨w, hw⟩ := lift_period p (ctr p Q) (ctr p B)
  have axis (t : Bool) : |axisAt p t z| ≤ (width p Q + width p B) / 2 := by
    let gap := endpointGap l Q B t (if t then w.2 else w.1)
    have e : |axisAt p t z| = (↑|gap| : ℝ) * d := by
      unfold z gap
      rw [hw, gap_scale p t w lq lb, abs_mul, abs_of_pos dp, Int.cast_abs]
    have m : |axisAt p t z| ≤ 0.58 * (width p Q + width p B) := by
      cases t
      · exact (max_le_iff.mp rough).1
      exact (max_le_iff.mp rough).2
    have approx : (↑|gap| : ℝ) ≤ 1.16 * (s : ℝ) := by
      apply le_of_mul_le_mul_right _ dp
      linarith only [e, m, scale]
    have strict : |gap| < s + 1 := by
      exact_mod_cast (show (↑|gap| : ℝ) < (s : ℝ) + 1 by linarith only [approx, small])
    rw [e, ← scale]
    exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (by omega)) dp.le
  exact max_le (axis false) (axis true)

end Orient.Rec.Fibre
