import SunHu.EvoMixture

/-! §8.1 and §9.1. Duality identifies the terminal density without
dividing by its common exterior factor. The actual jump count is
estimated by the incoming flow. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal
noncomputable section
namespace SunHu.Evo
variable {X : Type*} [MeasurableSpace X]

def Dual (μ : Measure X) (K R : Rate X) :=
  ∀ ⦃f g : X → ℝ⦄ ⦃M N : ℝ⦄, Test f M → Test g N →
    (∫ x, f x*K.act g x ∂μ) = ∫ x, g x*R.act f x ∂μ

namespace Dual
variable {μ : Measure X} {K R : Rate X} {f g : X → ℝ} {M N t : ℝ}
    [IsProbabilityMeasure μ] (h : Dual μ K R)
include h

theorem pad (a : Test f M) (b : Test g N) :
    (∫ x, f x*K.step K g x ∂μ) = ∫ x, g x*R.step K f x ∂μ := by
  have e (x : X) : g x*(K.remain x*f x) = f x*(K.remain x*g x) := by ring
  simp only [Rate.step,mul_add,←mul_div_assoc,e]
  have u := (a.mul (K.remain_test.mul b)).int μ
  rw [integral_add (((a.mul (K.act_test b)).int μ).div_const _) u,
    integral_add (((b.mul (R.act_test a)).int μ).div_const _) u,integral_div,
    integral_div,h a b]

theorem discrete (b : Test g N) (i : ℕ) :
    K.avg μ g i = (∫ x, g x*R.power K (fun _ => 1) i x ∂μ) := by
  induction i generalizing g N with
  | zero => simpa only [Rate.power,mul_one] using K.avg_zero μ b
  | succ i ih =>
    have a := R.power_test K test_one i
    rw [Rate.power,← h.pad a b]
    have e := K.walk_last μ b i
    apply e.trans
    apply (ih (K.markov_test b)).trans
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

theorem expectation (b : Test g N) (ht : 0 ≤ t) :
    (∫ x, g x ∂K.law μ t) = ∫ x, g x*R.density K t x ∂μ := by
  let F (i : ℕ) (x : X) := g x*R.power K (fun _ => 1) i x
  have a (i : ℕ) : Test (F i) (R.amp K^i*N) := by
    simpa only [mul_one,mul_comm N] using b.mul (R.power_test K test_one i)
  have e (x : X) : g x*R.density K t x = mix (fun i => F i x) (K.L*t) := by
    rw [Rate.density,Rate.flow,mix_sum,mix_sum,←tsum_mul_left]
    exact tsum_congr fun i => by dsimp only [F]; ring
  rw [K.law_expectation μ b ht]
  simp_rw [e]
  rw [mix_integral a (R.amp_pos K).le (mul_nonneg K.pos.le ht)]
  exact congrArg (fun v => mix v (K.L*t)) (funext (h.discrete b))

theorem normalized (ht : 0 ≤ t) : ∫ x, R.density K t x ∂μ = 1 := by
  let := K.law_prob μ ht
  simpa using (h.expectation test_one ht).symm

theorem marginal (ht : 0 ≤ t) :
    K.law μ t = μ.withDensity (fun x => ENNReal.ofReal (R.density K t x)) := by
  let := K.law_prob μ ht
  have b := R.density_test K ht
  ext A m
  have e := h.expectation (test_set m) ht
  have e' (x) : A.indicator 1 x * R.density K t x = A.indicator (R.density K t) x := by
    by_cases p : x ∈ A <;> simp [p]
  simp_rw [e'] at e
  rw [integral_indicator_one m, integral_indicator m] at e
  rw [withDensity_apply _ m,←ofReal_integral_eq_lintegral_ofReal (b.int μ).restrict
    (ae_of_all _ b.nonneg),←e,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem flux (ht : 0 ≤ t) :
    (∫ x, K.exit x ∂K.law μ t) = ∫ x, R.act (R.density K t) x ∂μ := by
  rw [h.expectation K.exit_test ht]
  have e := h (R.density_test K ht) test_one
  simp only [K.act_one,one_mul] at e
  exact (integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)).trans e

theorem bounded_count {δ : ℝ}
    (a : ∀ t ∈ Ioo (0:ℝ) 1, ∀ᵐ x ∂μ,
      R.act (R.density K t) x ≤ δ*R.density K t x) :
    (∫ z, jumps z ∂K.trace μ 1) ≤ δ := by
  apply K.count_le μ
  intro t t'
  rw [h.flux t'.1.le]
  have d := R.density_test K t'.1.le
  apply (integral_mono_ae ((R.act_test d).int μ) ((d.int μ).const_mul δ) (a _ t')).trans
  rw [integral_const_mul,h.normalized t'.1.le,mul_one]

end Dual

namespace Rate
variable {K R : Rate X} {t B D : ℝ}

/-- Compare the evolving and initial reverse exponents. The change in
the cumulative adjustment is only required along actual proposals. -/
theorem incoming (ht : t ∈ Icc (0:ℝ) 1) (x : X)
    (e : ∀ᵐ y ∂R.k x, R.adjust K t y-R.adjust K t x ≤ B ∧
      |K.exit y-K.exit x| ≤ D) :
    R.act (R.density K t) x ≤ exp (B+D)*R.exit x*R.density K t x := by
  apply le_trans (b:=∫ _ : X, exp (B+D)*R.density K t x ∂R.k x)
  · apply integral_mono_ae ((R.density_test K ht.1).int _) (integrable_const _)
    filter_upwards [e] with y g
    obtain ⟨a,b⟩ := g
    rw [R.density_exp K ht.1 y,R.density_exp K ht.1 x,←exp_add,exp_le_exp]
    have p : |t*(K.exit y-K.exit x)| ≤ D := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans b
    linarith [(abs_le.mp p).1]
  · rw [integral_const,smul_eq_mul,exit]
    exact le_of_eq (by ring)

end Rate
end SunHu.Evo

