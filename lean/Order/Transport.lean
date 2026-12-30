import Orient.Swap.Transport
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! The quadratic transport part of Lemma 7.2. The reference density
may vanish outside a measurable convex support. Finite KL divergence
implies the moment and entropy conditions for the midpoint argument. -/
noncomputable section
open MeasureTheory InformationTheory Filter Set
open scoped ENNReal
namespace Orient.Swap
open Couple

variable {d : ℕ} {P Q : Measure (Vec d)} {p q K : Vec d → ℝ}
  {s : Set (Vec d)} {c Z : ℝ}

private lemma gaussian_log_bound (h : Density P p) {a : ℝ} (ha : 0 < a) :
    ∃ f : Vec d → ℝ, Integrable f P ∧ ∀ᵐ x ∂P, -a * ‖x‖^2 - f x ≤ Real.log (p x) := by
  let g := fun x : Vec d => Real.exp (-a * ‖x‖^2)
  have hg : Integrable g := by
    apply Integrable.of_integral_ne_zero
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ha]
    positivity
  let f := fun x => g x / p x
  have hf : Integrable f P := by
    have m := h.meas
    rw [h.eq,integrable_withDensity_iff_integrable_smul' m.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [f,ENNReal.toReal_ofReal (h.nn _),smul_eq_mul]
    apply hg.mono_nonneg (by unfold g; fun_prop)
    · exact ae_of_all _ fun x => mul_nonneg (h.nn x) (div_nonneg (Real.exp_pos _).le (h.nn x))
    filter_upwards with x
    rcases (h.nn x).eq_or_lt with e|e
    · rw [← e,zero_mul]; exact (Real.exp_pos _).le
    exact (mul_div_cancel₀ _ e.ne').le
  refine ⟨f,hf,?_⟩
  filter_upwards [h.pos] with x hx
  have t := Real.log_le_sub_one_of_pos (div_pos (show 0 < g x from Real.exp_pos _) hx)
  rw [Real.log_div (Real.exp_pos _).ne' hx.ne',Real.log_exp] at t
  unfold f; linarith

private lemma density_llr [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ac : P ≪ Q) (hp : Density P p) (hq : Density Q q) :
    ∀ᵐ x ∂P, Real.log (p x) = llr P Q x + Real.log (q x) := by
  have ep : P.rnDeriv volume =ᵐ[volume] fun x => ENNReal.ofReal (p x) := by
    rw [hp.eq]; exact Measure.rnDeriv_withDensity _ hp.meas.ennreal_ofReal
  have eq : Q.rnDeriv volume =ᵐ[volume] fun x => ENNReal.ofReal (q x) := by
    rw [hq.eq]; exact Measure.rnDeriv_withDensity _ hq.meas.ennreal_ofReal
  have h := Measure.rnDeriv_mul_rnDeriv (κ := volume) ac
  filter_upwards [hp.ac.ae_le ep,hp.ac.ae_le eq,hp.ac.ae_le h,
    hp.pos,ac.ae_le hq.pos] with x a b e hn hx
  rw [Pi.mul_apply,b,a] at e
  have m := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hp.nn _),
    ENNReal.toReal_ofReal (hq.nn _)] at m
  have hpos := pos_of_mul_pos_left (m.trans_gt hn) hx.le
  rw [← m,Real.log_mul hpos.ne' hx.ne']
  rfl

private lemma growth_from_midpoint (hc : 0 < c) (hne : s.Nonempty)
    (low : ∃ b, ∀ x ∈ s, b ≤ K x)
    (conv : ∀ x ∈ s, ∀ y ∈ s, let m := interpolate (1/2) (x,y)
      m ∈ s ∧ K m ≤ (K x+K y)/2 - c/8*‖x-y‖^2) :
    ∃ b : ℝ, ∀ x ∈ s, c/8 * ‖x‖^2 ≤ K x + b := by
  obtain ⟨y,hy⟩ := hne
  obtain ⟨b,hb⟩ := low
  refine ⟨K y - 2*b + c/4*‖y‖^2,fun x hx => ?_⟩
  obtain ⟨hm,h⟩ := conv x hx y hy
  have e := norm_add_le (x-y) y
  rw [sub_add_cancel] at e
  have f : ‖x‖^2 ≤ 2*‖x-y‖^2 + 2*‖y‖^2 := by
    linarith [pow_le_pow_left₀ (norm_nonneg _) e 2,sq_nonneg (‖x-y‖-‖y‖)]
  linarith [hb _ hm,mul_le_mul_of_nonneg_left f hc.le]

private theorem finite_kl_moments [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hc : 0 < c) (km : Measurable K) (low : ∃ b, ∀ x ∈ s, b ≤ K x)
    (growth : ∃ b : ℝ, ∀ x ∈ s, c/8 * ‖x‖^2 ≤ K x + b)
    (den : Density Q q) (pos : ∀ x, 0 < q x → x ∈ s)
    (eq : ∀ x ∈ s, q x = Real.exp (-K x-Z)) (h : klDiv P Q ≠ ∞) :
    Integrable K P ∧ MemLp id 2 P ∧
      HasEntropy P (Z + (∫ x, K x ∂P) - (klDiv P Q).toReal) := by
  obtain ⟨ac,il⟩ := klDiv_ne_top_iff.mp h
  obtain ⟨p,hp⟩ := density_exists (ac.trans den.ac)
  have ps : ∀ᵐ x ∂P, x ∈ s := ac.ae_le (den.pos.mono pos)
  have ep : (fun x => Real.log (p x)) =ᵐ[P] fun x => llr P Q x - K x - Z := by
    filter_upwards [ps,density_llr ac hp den] with x hx ex
    rw [ex,eq x hx,Real.log_exp]; ring
  obtain ⟨b,hb⟩ := growth
  obtain ⟨m,hm⟩ := low
  obtain ⟨f,hf,e⟩ := gaussian_log_bound hp (show 0 < c/16 by positivity)
  have ik : Integrable K P := by
    refine integrable_between km (integrable_const m)
      ((((il.add hf).sub (integrable_const Z)).const_mul 2).add (integrable_const b)) ?_
    filter_upwards [ep,ps,e] with x hx hs he
    refine ⟨hm x hs,?_⟩
    simp only [Pi.add_apply,Pi.sub_apply]
    linarith [hb x hs]
  have im : MemLp id 2 P := by
    rw [memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable]
    refine ((ik.add (integrable_const b)).div_const (c/8)).mono_nonneg
      (by fun_prop) (ae_of_all _ fun _ => sq_nonneg _) ?_
    filter_upwards [ps] with x hx
    rw [le_div_iff₀' (by positivity)]
    exact hb x hx
  refine ⟨ik,im,inferInstance,im,p,hp.meas,hp.nn,hp.eq,
    ((il.sub ik).sub (integrable_const Z)).congr ep.symm,?_⟩
  have i : Integrable (fun x => llr P Q x - K x) P := il.sub ik
  rw [integral_congr_ae ep,integral_sub i (integrable_const Z),integral_sub il ik,
    integral_const,probReal_univ,one_smul,toReal_klDiv_of_measure_eq ac (by simp)]
  ring

theorem boltzmann_moments [IsProbabilityMeasure Q]
    (hc : 0 < c) (km : Measurable K) (low : ∃ b, ∀ x ∈ s, b ≤ K x)
    (conv : ∀ x ∈ s, ∀ y ∈ s, let m := interpolate (1/2) (x,y)
      m ∈ s ∧ K m ≤ (K x+K y)/2 - c/8*‖x-y‖^2)
    (den : Density Q q) (pos : ∀ x, 0 < q x → x ∈ s)
    (eq : ∀ x ∈ s, q x = Real.exp (-K x-Z)) :
    Integrable K Q ∧ MemLp id 2 Q ∧ (∫ x, q x) = 1 := by
  have qs : ∀ᵐ x ∂Q, x ∈ s := den.pos.mono pos
  have growth := growth_from_midpoint hc qs.exists low conv
  obtain ⟨ik,mq,_⟩ := finite_kl_moments hc km low growth den pos eq
    (show klDiv Q Q ≠ ∞ by simp)
  have e : (∫⁻ x, ENNReal.ofReal (q x)) = 1 := by
    have t : Q univ = 1 := measure_univ
    rwa [den.eq,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at t
  refine ⟨ik,mq,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ den.nn)
    den.meas.aestronglyMeasurable,e,ENNReal.toReal_one]

/-- Lemma 7.2 in Euclidean coordinates, including a hard constraint on
the support. The source law needs only finite relative entropy. -/
theorem transport_kl [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hc : 0 < c) (sm : MeasurableSet s) (km : Measurable K)
    (low : ∃ b, ∀ x ∈ s, b ≤ K x)
    (conv : ∀ x ∈ s, ∀ y ∈ s, let m := interpolate (1/2) (x,y)
      m ∈ s ∧ K m ≤ (K x+K y)/2 - c/8*‖x-y‖^2)
    (den : Density Q q) (pos : ∀ x, 0 < q x → x ∈ s)
    (eq : ∀ x ∈ s, q x = Real.exp (-K x-Z)) (h : klDiv P Q ≠ ∞) :
    ∃ J, Coupled P Q J ∧ (∀ J', Coupled P Q J' → cost J ≤ cost J') ∧
      cost J ≤ 4/c*(klDiv P Q).toReal := by
  have qs : ∀ᵐ x ∂Q, x ∈ s := den.pos.mono pos
  have growth := growth_from_midpoint hc qs.exists low conv
  obtain ⟨ik,_,hp⟩ := finite_kl_moments hc km low growth den pos eq h
  obtain ⟨iq,mq,norm⟩ := boltzmann_moments hc km low conv den pos eq
  obtain ⟨J,hJ,opt,b⟩ := transport_cost midpointTransport hp
    ((klDiv_ne_top_iff.mp h).1.ae_le qs) sm km ik low conv inferInstance mq iq den norm pos eq
  refine ⟨J,hJ,opt,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀' hc]
  linarith

end Orient.Swap
