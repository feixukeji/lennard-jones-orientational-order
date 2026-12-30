import Order.GuardVariance

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

lemma work_young {x p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (bound : x^2 ≤ q*p) : x ≤ p/8 + 2*q := by
  refine le_of_sq_le_sq ?_ (by positivity)
  linarith only [bound,sq_nonneg (p/8-2*q)]

lemma radius_five (w : Window) : 5 ≤ Mod.radius w := by
  have h : 1 < right w := (end_spec w (u := w.hi+1) (by linarith [w.hi_ge,w.he])).1
  have l := Exp.ell_pos (hn w) w.hm (zero_lt_one.trans h)
  unfold Mod.radius
  linarith [show 0 < 10 / Exp.ell w.m w.n (right w) by positivity]

lemma mean_linear {d : ℕ} {K : Vec d → ℝ} {t : ℝ}
    (P : MassPath K) (ht : 0 < t) (f : Vec d →L[ℝ] ℝ) :
    Integrable f (probability (P.energy t)) ∧ (∫ x, f x ∂probability (P.energy t)) = 0 := by
  have hp := probability_gibbs (P.regular ht)
  have := hp.1
  refine ⟨f.integrable_comp ((gibbs_second (P.regular ht) hp).integrable (by norm_num)),?_⟩
  simpa only [InnerProductSpace.toDual_symm_apply] using
    centered_mean_zero P ht ((InnerProductSpace.toDual ℝ (Vec d)).symm f)

variable {b : Record} {p : Period} {y : b.Space} {l q c t : ℝ} (G : Net b p y l q)

lemma cost_positive (A : Frames b) (hc : 0 < c) (ht : 0 < t) (v : InputVec b) :
    0 ≤ G.physicalCost A c t v :=
  add_nonneg (mul_nonneg (half_pos hc).le (G.gradient_nn ..)) (by positivity)

lemma cost_gradient (A : Frames b) (hc : 0 < c) (ht : 0 < t) (v : InputVec b) :
    G.gradient true (axesBack A v) ≤ 2/c * G.physicalCost A c t v := by
  rw [physicalCost,mul_add,← mul_assoc,show 2/c*(c/2) = 1 by field_simp,one_mul]
  exact le_add_of_nonneg_right (by positivity)

lemma price_gradient {d : ℕ} {F : Vec d → ℝ} {H : Vec d → ℝ}
    (sm : ContDiff ℝ 2 H) (f : Vec d →L[ℝ] ℝ) (eq : ∀ z, F z = -(H z)/6+f z)
    (z v : Vec d) {p M : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ M) (D : ℝ)
    (est : (fderiv ℝ H z v - D)^2 ≤ M*p) :
    fderiv ℝ F z v ≤ f v-D/6+p/8+2*M := by
  have e : F = fun x => f x - (6:ℝ)⁻¹*H x := funext fun x => by rw [eq]; ring
  have young := work_young (x := (D - fderiv ℝ H z v)/6) hp hm
    (by linarith only [est,mul_nonneg hm hp])
  have df := sm.differentiable (by norm_num) z
  rw [e,fderiv_fun_sub f.differentiableAt (df.const_mul _),fderiv_const_mul df,f.fderiv,
    sub_apply,smul_apply,smul_eq_mul]
  linarith only [young]

lemma price_expectation {d : ℕ} {F H D : Vec d → ℝ}
    (f : Vec d →L[ℝ] ℝ) (eq : ∀ z, F z = -(H z)/6+f z)
    {K : Vec d → ℝ} (P : MassPath K) (ht : 0 < t)
    (ih : Integrable H (probability (P.energy t))) (id : Integrable D (probability (P.energy t)))
    {M : Vec d → ℝ} {A : ℝ} (fee : Budget (probability (P.energy t)) M A)
    (err : ∀ x, |H x - D x| ≤ M x) :
    let μ := probability (P.energy t)
    Integrable F μ ∧ |(∫ z, F z ∂μ) + (∫ z, D z ∂μ)/6| ≤ A/6 := by
  intro μ
  obtain ⟨int,zero⟩ := mean_linear P ht f
  have e : F = fun x => f x - (6:ℝ)⁻¹*H x := funext fun x => by rw [eq]; ring
  rw [e,integral_sub int (ih.const_mul _),integral_const_mul,zero]
  refine ⟨int.sub (ih.const_mul _),?_⟩
  have cost := (norm_integral_le_integral_norm (μ := μ) (fun z => H z-D z)).trans
    ((integral_mono (ih.sub id).norm fee.1 (fun x => err x)).trans fee.2)
  rw [integral_sub ih id,Real.norm_eq_abs] at cost
  rw [abs_le] at cost ⊢
  constructor <;> linarith only [cost.1,cost.2]

end Orient.Vib.Pinned.Net
