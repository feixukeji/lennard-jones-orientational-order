import Orient.Rec.Fibre.Small

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q B : Cell}

/-- The size ratio bound also holds across a small gap. -/
theorem comparable_sides (hx : r.admissible j p X) (reg : Code.Regular r j p X B)
    (q : Q ∈ leaves r.a (r.a.M j) p (fixed r j p X))
    (nearby : sepDist p (ctr p Q) (ctr p B) ≤ 2*(width p Q + width p B)) :
    side (r.a.M j) B ≤ 2 * side (r.a.M j) Q := by
  have half (s : ℝ) (n : ℕ) : 2 * (s / 2^(n+1)) = s / 2^n := by
    rw [pow_succ]; ring
  by_cases lev : Q.1 ≤ B.1 + 1
  · unfold side
    rw [← half _ B.1]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (by positivity) (pow_le_pow_right₀ (by norm_num) lev)) (by norm_num)
  rcases Q with ⟨_|l,i,k⟩
  · exact (lev (Nat.zero_le _)).elim
  change ¬ l+1 ≤ B.1+1 at lev
  let P : Cell := (l,i/2,k/2)
  have scale : 2 * width p P ≤ width p B := by
    change 2 * (p.L / 2^l) ≤ p.L / 2^B.1
    rw [← half _ B.1]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left p.pos.le
      (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))) (by norm_num)
  -- The parent did not stop, so it has a nearby fixed point in the gauge.
  have nstop : ¬stop r.a (r.a.M j) p (fixed r j p X) P := by
    simpa [P] using (Finset.mem_filter.mp q).2.2 l (Nat.lt_succ_self l)
  have bad := (not_or.mp nstop).2
  push Not at bad
  obtain ⟨y,hy,close⟩ := bad
  let z := liftAt p (ctr p P) y
  rw [mul_div_assoc] at close
  change gauge p (z-ctr p P) ≤ 32 * width p P at close
  have gap : sepDist p (ctr p P) (ctr p B) < 4 * width p B := by
    have d : sepDist p (ctr p (l+1,i,k)) (ctr p P) ≤ width p P :=
      (p.sep_le_norm _ _).trans (parent_distance p l i k)
    rw [p.sep_symm] at d
    have w : 2 * width p (l+1,i,k) = width p P := half p.L l
    refine (p.sep_triangle _ (ctr p (l+1,i,k)) _).trans_lt ?_
    linarith only [nearby,d,w,scale,width_pos p B]
  -- Combine the shift of the parent's lift with the shift between the centres.
  obtain ⟨u,hu⟩ := p.sep_approx gap
  obtain ⟨v,hv⟩ := (p.wrap_spec z).2
  rw [show p.wrap z = y from (lift_spec hx (fixed_subset hy) _).1] at hv
  have st := (Finset.mem_filter.mp reg.1).2.1.resolve_left reg.2.not_gt
  have far := (st y hy).trans_le (nearest p y (ctr p B) (v+u))
  rw [mul_div_assoc,p.shift_add,← add_assoc,← hv,
    show z+p.shift u-ctr p B = (z-ctr p P)+(ctr p P-ctr p B+p.shift u) by abel] at far
  have bound := far.trans_le ((gauge_add _ _ _).trans (add_le_add close (gauge_bound _ _)))
  change 32 * width p B < _ at bound
  linarith only [bound,hu,scale,width_pos p B]

end Orient.Rec.Fibre
