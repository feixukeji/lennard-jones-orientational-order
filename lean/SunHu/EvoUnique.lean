import SunHu.EvoDual

/-! Uniqueness for the bounded-rate forward equation on finite
positive measures. Time dependence of the flux comes from the law.
No differentiability in total variation is required. -/
open MeasureTheory ProbabilityTheory Set Filter Real Topology
open scoped ENNReal
noncomputable section
namespace SunHu.Evo
variable {X : Type*} [MeasurableSpace X]

def eval (P : ℝ → Measure X) (f : X → ℝ) (t : ℝ) := ∫ x, f x ∂P t

structure Forward (μ : Measure X) (K : Rate X) (P : ℝ → Measure X) : Prop where
  finite : ∀ t ∈ Icc (0:ℝ) 1, IsFiniteMeasure (P t)
  initial : P 0 = μ
  cont : ∀ ⦃f M⦄, Test f M → ContinuousOn (eval P f) (Icc 0 1)
  derivative : ∀ ⦃f M⦄, Test f M → ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (eval P f)
    (∫ x, (∫ y, f y-f x ∂K.k x) ∂P t) t

namespace Rate
variable (K : Rate X) (μ : Measure X) [IsProbabilityMeasure μ]

theorem law_forward : Forward μ K (K.law μ) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    let := K.law_prob μ ht.1
    infer_instance
  · let := K.law_prob μ (le_refl 0)
    ext A m
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    rw [←measureReal_def,←measureReal_def,←integral_indicator_one m,←integral_indicator_one m,
      K.law_expectation μ (test_set m) le_rfl,mul_zero,mix_zero,K.avg_zero μ (test_set m)]
  · intro f M h
    exact ContinuousOn.congr (f:=fun t => mix (K.avg μ f) (K.L*t))
      (fun t a => (K.forward μ h a.1).continuousAt.continuousWithinAt)
      (fun t a => K.law_expectation μ h a.1)
  · intro f M h t a
    apply (K.forward μ h a.1.le).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds a.1] with u h' using K.law_expectation μ h h'.le

theorem generator (K : Rate X) {f : X → ℝ} {M : ℝ} (h : Test f M)
    (P : Measure X) [IsFiniteMeasure P] :
    (∫ x, (∫ y, f y-f x ∂K.k x) ∂P) =
    K.L*((∫ x, K.step K f x ∂P)-(∫ x, f x ∂P)) := by
  rw [←integral_sub ((K.markov_test h).int _) (h.int _),←integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [integral_sub (h.int _) (integrable_const _),integral_const,smul_eq_mul,step,remain,act,exit]
  have := K.pos
  field_simp
  ring

end Rate

namespace Forward
variable {P Q : ℝ → Measure X} {K : Rate X} {μ : Measure X}

theorem const_mass (h : Forward μ K P) {t : ℝ} (a : t ∈ Icc (0:ℝ) 1) :
    (P t).real univ = μ.real univ := by
  rcases a.1.eq_or_lt with v|v
  · rw [←v,h.initial]
  obtain ⟨u,b,e⟩ := exists_hasDerivAt_eq_slope (eval P (fun _ => 1)) (fun _ => 0) v
    ((h.cont test_one).mono (Icc_subset_Icc_right a.2)) (by
      intro u b
      simpa using h.derivative test_one u ⟨b.1,b.2.trans_le a.2⟩)
  let := h.finite t a
  have prob := h.finite 0 (left_mem_Icc.mpr zero_le_one)
  simp only [eval,integral_const,smul_eq_mul,mul_one,sub_zero] at e
  exact h.initial ▸ sub_eq_zero.mp ((div_eq_zero_iff.mp e.symm).resolve_right v.ne')

theorem comparison (h : Forward μ K P) (r : Forward μ K Q) (n : ℕ) {f : X → ℝ}
    (b : Test f 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    eval P f t - eval Q f t ≤ (μ.real univ)*(1-(exp K.L)⁻¹)^n := by
  induction n generalizing f t with
  | zero =>
    let := h.finite t ht
    have t1 := integral_mono (b.int (P t)) (integrable_const 1) b.upper
    simp only [integral_const,smul_eq_mul,mul_one,h.const_mass ht] at t1
    rw [pow_zero,mul_one]
    exact (sub_le_self _ (integral_nonneg b.nonneg)).trans t1
  | succ n ih =>
    let A := μ.real univ * (1-(exp K.L)⁻¹)^n
    have nn : 0 ≤ 1-(exp K.L)⁻¹ :=
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_exp_iff.mpr K.pos.le))
    have p : 0 ≤ A := mul_nonneg measureReal_nonneg (pow_nonneg nn _)
    let d := fun g s => eval P g s - eval Q g s
    let b' := K.markov_test b
    have v (s : ℝ) (e : s ∈ Ioo (0:ℝ) 1) :
        HasDerivAt (d f) (K.L*(d (K.step K f) s - d f s)) s := by
      let := h.finite s (Ioo_subset_Icc_self e)
      let := r.finite s (Ioo_subset_Icc_self e)
      apply ((h.derivative b s e).sub (r.derivative b s e)).congr_deriv
      rw [K.generator b,K.generator b]
      unfold d eval
      ring
    have g (s : ℝ) (e : s ∈ Ioo (0:ℝ) 1) :
        K.L*(d (K.step K f) s - d f s) ≤ K.L*(A-d f s) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right (ih b' (Ioo_subset_Icc_self e)) _) K.pos.le
    have i : d f 0 ≤ 0 := by simp [d,eval,h.initial,r.initial]
    apply (Jump.scalar (v:=fun s => K.L*(d (K.step K f) s - d f s))
      K.pos.le p i ((h.cont b).sub (r.cont b)) v g ht).trans
    rw [pow_succ]
    unfold A
    exact le_of_eq (by ring)

theorem unique (h : Forward μ K P) (r : Forward μ K Q)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : P t = Q t := by
  have p : 0 ≤ 1-(exp K.L)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_exp_iff.mpr K.pos.le))
  have e := (tendsto_pow_atTop_nhds_zero_of_lt_one p
    (by linarith [inv_pos.mpr (exp_pos K.L)])).const_mul (μ.real univ)
  rw [mul_zero] at e
  let := h.finite t ht
  let := r.finite t ht
  ext A m
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [←measureReal_def,←measureReal_def,←integral_indicator_one m,←integral_indicator_one m]
  exact le_antisymm
    (sub_nonpos.mp (ge_of_tendsto' e fun n => h.comparison r n (test_set m) ht))
    (sub_nonpos.mp (ge_of_tendsto' e fun n => r.comparison h n (test_set m) ht))

end Forward
end SunHu.Evo

