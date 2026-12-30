import Orient.Vib.Fin.Halving

/-! Uniform force and curvature bounds. The constants below are independent
of the join, including on the whole exterior part of the continuation. -/
noncomputable section
open Real Set
namespace Orient.Vib.FinVol.Radial

private lemma singular {x : ℝ} (a : 3/4 ≤ x) (b : x < 1) :
    1/(1-x) ≤ exp 12 * raw x := by
  have p := sub_pos.mpr b
  have u : 0 < x-1/2 := by linarith
  have h : exp (-12) ≤ exp (-3/(x-1/2)) :=
    exp_le_exp.mpr ((le_div_iff₀ u).mpr (by linarith))
  have v : 1 ≤ exp 12 * exp (-3/(x-1/2)) := by
    exact le_trans (by rw [← exp_add,add_neg_cancel,exp_zero])
      (mul_le_mul_of_nonneg_left h (exp_pos _).le)
  rw [formula (by linarith),← mul_div_assoc]
  exact (one_div_le_one_div_of_le (by positivity) (pow_le_of_le_one p.le (by linarith)
    (by decide : 8 ≠ 0))).trans (div_le_div_of_nonneg_right v (by positivity))

private def K := 48+8*exp 12

private lemma near_one {x : ℝ} (a : 3/4 ≤ x) (b : x < 1) :
    deriv raw x + deriv (deriv raw) x ≤
      (K + K^2 + 8*(exp 12)^2) * (1+raw x)^3 := by
  have p := sub_pos.mpr b
  have q : 0 < x-1/2 := by linarith
  have v := raw_nonneg x
  have d : 3/(x-1/2)^2 ≤ 48 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have k : 0 < K := by unfold K; positivity
  have f : rate x ≤ K*(1+raw x) := by
    unfold rate K
    rw [show 8/(1-x) = 8*(1/(1-x)) by ring]
    linarith [singular a b,exp_pos 12]
  have g : rate x ^ 2 ≤ (K*(1+raw x))^2 :=
    pow_le_pow_left₀ (by unfold rate; positivity) f _
  have z : 8/(1-x)^2 ≤ 8*(exp 12*(1+raw x))^2 := by
    rw [show 8/(1-x)^2 = 8*(1/(1-x))^2 by rw [div_pow,one_pow]; ring]
    gcongr
    exact (singular a b).trans (by gcongr; linarith)
  have e : -6/(x-1/2)^3 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  rw [first_eq (by linarith) b,second_eq (by linarith) b,← mul_add]
  calc
    _ ≤ (1+raw x)*(K*(1+raw x)^2 + ((K*(1+raw x))^2+8*(exp 12*(1+raw x))^2)) := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ v)
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      linarith [mul_le_mul_of_nonneg_left (le_self_pow₀
        (show 1 ≤ 1+raw x by linarith) (by decide : 2 ≠ 0)) k.le]
    _ = _ := by ring

private lemma polynomial : ∃ D : ℝ, 0 ≤ D ∧ ∀ x < 1,
    deriv raw x + deriv (deriv raw) x ≤ D*(1+raw x)^3 := by
  have d := smooth_first.continuousOn_deriv_of_isOpen isOpen_Iio le_rfl
  obtain ⟨A,h⟩ := isCompact_Icc.bddAbove_image ((smooth_first.continuousOn.add d).mono
    (show Icc (1/2:ℝ) (3/4) ⊆ Iio 1 from fun _ e => e.2.trans_lt (by norm_num)))
  let D := max (max 0 A) (K+K^2+8*(exp 12)^2)
  have p : 0 ≤ D := le_max_of_le_left (le_max_left _ _)
  refine ⟨D,p,fun x hx => ?_⟩
  have e := raw_nonneg x
  rcases le_total (3/4) x with a|a
  · exact (near_one a hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  refine le_trans ?_ (le_mul_of_one_le_right p (one_le_pow₀ (by linarith)))
  rcases le_total x (1/2) with b|b
  · rw [flat_first b,flat_second b,add_zero]; exact p
  exact (h (mem_image_of_mem _ ⟨b,a⟩)).trans (le_max_of_le_left (le_max_right _ _))

def strength (c x : ℝ) := deriv (cut c) x + deriv (deriv (cut c)) x

lemma positive {c : ℝ} (hc : c < 1) (x : ℝ) : 0 ≤ strength c x :=
  add_nonneg (monotone hc).deriv_nonneg ((curvature hc).choose_spec x).1

lemma strength_flat {c x : ℝ} (h : 3/4 < c) (e : c < 1) (a : x ≤ 1/2) :
    strength c x = 0 := by
  have z : x ≤ c := by linarith
  rw [strength,show deriv (cut c) = force c from funext fun t => (cut_deriv e t).deriv,
    (force_deriv e x).deriv,min_eq_left z,force,ite_eq_left z,flat_first a,flat_second a,add_zero]

lemma strength_polynomial : ∃ D : ℝ, 0 < D ∧ ∀ c < 1, ∀ x,
    strength c x ≤ D*(1+cut c x)^3 := by
  obtain ⟨D,p,d⟩ := polynomial
  refine ⟨2*D+2,by positivity,fun c hc x => ?_⟩
  have a := nonneg hc x
  rw [strength,show deriv (cut c) = force c from funext fun t => (cut_deriv hc t).deriv,
    (force_deriv hc x).deriv,force]
  rcases le_total x c with u|u
  · rw [ite_eq_left u,min_eq_left u,cut,ite_eq_left u]
    exact (d _ (u.trans_lt hc)).trans (mul_le_mul_of_nonneg_right (by linarith)
      (pow_nonneg (add_nonneg zero_le_one (raw_nonneg _)) _))
  have z : cut c x = raw c + deriv raw c*(x-c) + deriv (deriv raw) c/2*(x-c)^2 := by
    rcases u.eq_or_lt with rfl|w
    · simp [cut]
    rw [cut,ite_eq_right w.not_ge]
  have t : (if x ≤ c then deriv raw x else deriv raw c + deriv (deriv raw) c*(x-c)) =
      deriv raw c + deriv (deriv raw) c*(x-c) := by
    rcases u.eq_or_lt with rfl|w
    · simp
    exact ite_eq_right w.not_ge
  rw [t,min_eq_right u]
  have f := first_nonneg hc
  have g := second_nonneg hc
  have e := sub_nonneg.mpr u
  have v := raw_nonneg c
  have r : raw c ≤ cut c x := by
    linarith [mul_nonneg f e,mul_nonneg g (sq_nonneg (x-c))]
  have w := (d c hc).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl r) 3) p)
  have q : 1+cut c x ≤ (1+cut c x)^3 := le_self_pow₀ (by linarith) (by decide)
  linarith only [w,q,z,f,g,v,mul_nonneg f e,mul_nonneg g (sq_nonneg (x-c-1)),
    mul_nonneg g (sq_nonneg (x-c))]

theorem strength_bound (p : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ c < 1, ∀ x,
    strength c x ^ p ≤ A * exp (cut c x/2) := by
  obtain ⟨D,d,h⟩ := strength_polynomial
  refine ⟨D^p * 2^(3*p) * (Nat.factorial (3*p):ℝ) * exp (1/2),by positivity,?_⟩
  intro c hc x
  have e := nonneg hc x
  have b := pow_div_factorial_le_exp _ (by positivity : 0 ≤ (1+cut c x)/2) (3*p)
  rw [div_pow,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)] at b
  refine (pow_le_pow_left₀ (positive hc x) (h c hc x) p).trans ?_
  rw [mul_pow,← pow_mul,mul_assoc _ (exp _),← exp_add,← add_div]
  linarith only [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ D^p)]

end Orient.Vib.FinVol.Radial
