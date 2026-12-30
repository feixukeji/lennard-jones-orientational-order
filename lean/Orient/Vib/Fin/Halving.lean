import Orient.Vib.Fin.WallLimit

/-! A power gap for the radial wall, uniform up to and beyond the
quadratic join. It suffices to control the two derivatives at the join. -/
noncomputable section
open Real
namespace Orient.Vib.FinVol.Radial
variable {c : ℝ}

lemma force_lower (h : 3/4 < c) (e : c < 1) :
    8 * raw c ≤ (1-c)*deriv raw c := by
  have p := sub_pos.mpr e
  have q : 8 ≤ (1-c)*rate c := by
    rw [rate,mul_add,mul_div_cancel₀ _ p.ne']
    exact le_add_of_nonneg_left (by positivity)
  rw [first_eq (by linarith) e]
  linarith only [mul_le_mul_of_nonneg_right q (raw_nonneg c)]

lemma curvature_lower (h : 3/4 < c) (e : c < 1) :
    deriv raw c ≤ c*deriv (deriv raw) c := by
  have h' : 1/2 < c := by linarith
  have p := sub_pos.mpr e
  have q := sub_pos.mpr h'
  have a : 6/(c-1/2)^3 ≤ (3/(c-1/2)^2)^2 := by
    have b : c-1/2 < 1 := by linarith
    generalize c-1/2 = z at q b ⊢
    field_simp
    linarith
  have b : 1 ≤ c*(8/(1-c)) := by field_simp; linarith
  have w : 0 ≤ rate c := by unfold rate; positivity
  have d : (8/(1-c))*rate c ≤ rate c^2 + (-6/(c-1/2)^3 + 8/(1-c)^2) := by
    rw [neg_div]
    unfold rate
    linarith only [a,show 0 ≤ 8/(1-c)^2 by positivity,
      show 0 ≤ 3/(c-1/2)^2*(8/(1-c)) by positivity]
  rw [first_eq h' e,second_eq h' e,mul_left_comm c]
  apply mul_le_mul_of_nonneg_left _ (raw_nonneg _)
  exact (le_mul_of_one_le_left w b).trans ((mul_assoc _ _ _).le.trans
    (mul_le_mul_of_nonneg_left d (by linarith)))

theorem half_bound (h : 3/4 < c) (e : c < 1) (x : ℝ) :
    4 * cut c (x/2) ≤ cut c x := by
  have p := force_lower h e
  have f := first_nonneg e
  have g := second_nonneg e
  rcases le_total x 1 with v|v
  · rw [cut,ite_eq_left (by linarith : x/2 ≤ c),flat (by linarith),mul_zero]
    exact nonneg e x
  rcases le_total (x/2) c with u|u
  · refine (mul_le_mul_of_nonneg_left (monotone e u) (by norm_num : (0:ℝ) ≤ 4)).trans
      (le_trans ?_ (monotone e v))
    rw [cut,ite_eq_left le_rfl,cut,ite_eq_right e.not_ge]
    linarith only [p,raw_nonneg c,mul_nonneg g (sq_nonneg (1-c))]
  have a : 2*raw c ≤ c*deriv raw c := by
    linarith only [p,raw_nonneg c,mul_nonneg (show 0 ≤ 2*c-1 by linarith) f]
  rcases u.eq_or_lt with u|u
  · rw [← u,cut,ite_eq_left le_rfl,cut,ite_eq_right (by linarith : ¬x ≤ c)]
    linarith [mul_nonneg g (sq_nonneg (x-c)),mul_nonneg f (sub_nonneg.mpr v),raw_nonneg c]
  rw [cut,ite_eq_right u.not_ge,cut,ite_eq_right (by linarith : ¬x ≤ c)]
  linarith only [a,mul_le_mul_of_nonneg_left (curvature_lower h e)
    (by linarith : 0 ≤ x-3*c/2)]

end Orient.Vib.FinVol.Radial
