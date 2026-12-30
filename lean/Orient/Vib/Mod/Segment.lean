import Orient.Vib.Mod.Dual

/-! The curvature on a chord is controlled by the two endpoint
majorants. No monotonicity assumption on the continuation is needed. -/
noncomputable section
open Set Real Orient.Vib.FinVol
namespace Orient.Vib.Mod

namespace Segment
open Orient.Vib.FinVol.Radial

private def bound (x : ℝ) := raw x * (1/(x-1/2)^4 + 1/(1-x)^2)

private lemma sandwich {x : ℝ} (p : 1/2 < x) (q : x < 1) :
    bound x ≤ deriv (deriv raw) x ∧ deriv (deriv raw) x ≤ 140*bound x := by
  have h : 0 < x-1/2 := by linarith
  have g : 0 < 1-x := by linarith
  have a : 6/(x-1/2)^3 ≤ 3/(x-1/2)^4 := by
    have z : x-1/2 ≤ 1/2 := by linarith
    generalize x-1/2 = u at h z ⊢
    field_simp
    linarith
  have z : 0 ≤ 1/(x-1/2)^4 := by positivity
  have t : 0 ≤ 1/(1-x)^2 := by positivity
  have w : 0 ≤ 6/(x-1/2)^3 := by positivity
  rw [bound,second_eq p q,neg_div,Radial.rate,mul_left_comm 140]
  have e : (3/(x-1/2)^2)^2 = 9/(x-1/2)^4 := by rw [div_pow,← pow_mul]; norm_num
  have f : (8/(1-x))^2 = 64/(1-x)^2 := by rw [div_pow]; norm_num
  simp only [div_eq_mul_inv] at a z t w e f ⊢
  constructor <;> apply mul_le_mul_of_nonneg_left _ (raw_nonneg _)
  · linarith only [a,z,t,e,f,show 0 ≤ 3*((x-1/2)^2)⁻¹*(8*(1-x)⁻¹) by positivity]
  linarith only [w,z,t,e,f,sq_nonneg (3*((x-1/2)^2)⁻¹-8*(1-x)⁻¹)]

private lemma mono {x y : ℝ} (px : 1/2 < x) (h : x ≤ y) (py : y < 1) :
    bound x ≤ bound y := by
  have a (u) (hu : u ∈ Icc x y) : 0 < u-1/2 := by linarith [hu.1]
  have b (u) (hu : u ∈ Icc x y) : u < 1 := hu.2.trans_lt py
  have p : raw x ≤ raw y := by
    have r := monotone py h
    rwa [Radial.cut,Radial.cut,ite_eq_left h,ite_eq_left le_rfl] at r
  have g : raw x/(x-1/2)^4 ≤ raw y/(y-1/2)^4 := by
    rcases h.eq_or_lt with he|he
    · rw [he]
    let F := fun t => raw t/(t-1/2)^4
    have d (u) (hu : u ∈ Icc x y) :=
      (first (b u hu)).div (((hasDerivAt_id' u).sub_const (1/2:ℝ)).pow 4)
        (pow_ne_zero 4 (a u hu).ne')
    obtain ⟨u,hu,e⟩ := exists_deriv_eq_slope F he
      (fun u hu => (d u hu).continuousAt.continuousWithinAt)
      (fun u hu => (d u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt)
    have i := Ioo_subset_Icc_self hu
    have z := a u i
    have f := b u i
    have j : 4 ≤ Radial.rate u*(u-1/2) := by
      have l : 4 ≤ 3/(u-1/2) := (le_div_iff₀ z).mpr (by linarith)
      rw [Radial.rate,add_mul,show 3/(u-1/2)^2*(u-1/2) = 3/(u-1/2) by field_simp]
      have := sub_pos.mpr f
      exact le_add_of_le_of_nonneg l (by positivity)
    have w : 0 ≤ deriv F u := by
      have t := (d u i).deriv
      unfold F
      erw [t,first_eq (by linarith) f]
      apply div_nonneg _ (sq_nonneg _)
      norm_num
      linarith only [mul_nonneg (mul_nonneg (raw_nonneg u) (pow_nonneg z.le 3))
        (sub_nonneg.mpr j)]
    rw [e] at w
    rw [le_div_iff₀ (sub_pos.mpr he),zero_mul] at w
    exact sub_nonneg.mp w
  simp only [bound,mul_add,← mul_div_assoc,mul_one]
  apply add_le_add g
  have := raw_nonneg y
  have := sub_pos.mpr py
  gcongr

lemma compare {c x y : ℝ} (hc : c < 1) (h : x ≤ y) :
    strength c x ≤ 140*strength c y := by
  have d := ((contDiff_succ_iff_deriv (n := 1)).mp (smooth hc)).2.2
  have m := monotone_of_deriv_nonneg d.differentiable_one
    (fun u => ((curvature hc).choose_spec u).1)
  have q : deriv (deriv (Radial.cut c)) x ≤ 140*deriv (deriv (Radial.cut c)) y := by
    rw [show deriv (Radial.cut c) = force c from funext fun t => (cut_deriv hc t).deriv,
      (force_deriv hc x).deriv,(force_deriv hc y).deriv]
    have z := (min_le_right y c).trans_lt hc
    have e := min_le_min_right c h
    rcases le_or_gt (min x c) (1/2) with a|a
    · rw [flat_second a]
      exact mul_nonneg (by norm_num) (second_nonneg z)
    exact (sandwich a (e.trans_lt z)).2.trans (mul_le_mul_of_nonneg_left
      ((mono a e z).trans (sandwich (a.trans_le e) z).1) (by norm_num))
  unfold strength
  linarith [m h,(monotone hc).deriv_nonneg (x := y)]

end Segment

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c t : ℝ}

lemma chord_strength (hc : c < 1) (ht : t ∈ Icc (0:ℝ) 1) (x y : E) :
    Radial.strength c ‖(1-t) • x+t • y‖ ≤
      140*(Radial.strength c ‖x‖ + Radial.strength c ‖y‖) := by
  have m : ‖(1-t) • x+t • y‖ ≤ max ‖x‖ ‖y‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ht.1,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)).trans_eq (by ring)
  refine (Segment.compare hc m).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rcases max_choice ‖x‖ ‖y‖ with h|h
  · rw [h]; exact le_add_of_nonneg_right (Radial.positive hc _)
  rw [h]; exact le_add_of_nonneg_left (Radial.positive hc _)

theorem chord_hessian (hc : c ∈ Ioo (3/4:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (x y v : E) :
    D₂ (penalty c) ((1-t) • x+t • y) v v ∈ Icc 0
      (280*(Radial.strength c ‖x‖ + Radial.strength c ‖y‖)*‖v‖^2) := by
  have h := penalty_hessian hc (Radial.curvature hc.2).choose_spec ((1-t) • x+t • y) v
  exact ⟨h.1.1,h.2.trans (mul_le_mul_of_nonneg_right
    (by linarith only [chord_strength hc.2 ht x y]) (sq_nonneg _))⟩

end Orient.Vib.Mod
