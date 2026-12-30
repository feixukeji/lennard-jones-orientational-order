import SunHu.EvoKernel

/-! §8.1. Existence of the bounded positive-density evolution at
arbitrary time for a bounded incoming kernel. The bounds in this
module can depend on the volume. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal
noncomputable section
namespace SunHu.Evo
variable {X : Type*} [MeasurableSpace X]
variable {M A u : ℝ} {F : ℕ → X → ℝ}

theorem mix_measurable (m : ∀ i, Measurable (F i)) (u : ℝ) :
    Measurable (fun x => mix (fun i => F i x) u) := by
  simp_rw [mix_sum]
  exact Measurable.tsum (fun i => measurable_const.mul (m i))

theorem mix_integral (h : ∀ i, Test (F i) (A^i*M)) (a : 0 ≤ A) (t : 0 ≤ u)
    (μ : Measure X) [IsFiniteMeasure μ] :
    ∫ x, mix (fun i => F i x) u ∂μ = mix (fun i => ∫ x, F i x ∂μ) u := by
  simp_rw [mix_sum]
  have b (i : ℕ) : ‖∫ x, ‖weight u i * F i x‖ ∂μ‖ ≤
      M*μ.real univ * (weight u i * A^i) := by
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp_rw [norm_mul, Real.norm_of_nonneg (weight_pos t i)]
    rw [integral_const_mul]
    have e := integral_mono ((h i).int μ).norm (integrable_const (A^i*M))
      (fun x => (h i).abs_le x)
    rw [integral_const,smul_eq_mul] at e
    exact (mul_le_mul_of_nonneg_left e (weight_pos t i)).trans (by exact le_of_eq (by ring))
  have v : Growth (fun i : ℕ => A^i) 1 A := fun i => by simp [abs_of_nonneg (pow_nonneg a i)]
  rw [← integral_tsum_of_summable_integral_norm (fun i => ((h i).int μ).const_mul (weight u i))
    (Summable.of_norm_bounded ((v.weighted a u).mul_left (M*μ.real univ)) b)]
  simp_rw [integral_const_mul]

namespace Rate
variable (R K : Rate X) {t : ℝ} {f : X → ℝ}

def power (f : X → ℝ) : ℕ → X → ℝ
  | 0 => f
  | i+1 => R.step K (power f i)

def amp := R.L/K.L+1

theorem amp_pos : 0 < R.amp K := add_pos (div_pos R.pos K.pos) one_pos

theorem power_test (h : Test f M) (i : ℕ) : Test (R.power K f i) ((R.amp K)^i*M) := by
  induction i with
  | zero => simpa [power] using h
  | succ i ih =>
    rw [pow_succ',mul_assoc]
    exact R.step_test K ih

theorem growth (h : Test f M) (x : X) :
    Growth (fun i => R.power K f i x) M (R.amp K) := fun i => by
  rw [mul_comm]; exact (R.power_test K h i).abs_le x

def flow (f : X → ℝ) (t : ℝ) (x : X) :=
  mix (fun i => R.power K f i x) (K.L*t)

theorem flow_zero (f : X → ℝ) (x : X) : R.flow K f 0 x = f x := by
  rw [flow,mul_zero,mix_zero,power]

theorem flow_test (h : Test f M) (ht : 0 ≤ t) :
    Test (R.flow K f t) (exp (R.L*t)*M) := by
  have p := mul_nonneg K.pos.le ht
  have a := (R.amp_pos K).le
  refine ⟨mix_measurable (fun i => (R.power_test K h i).measurable) _,?_,?_,
    mul_nonneg (exp_pos _).le h.bnd⟩
  · intro x
    rw [flow,mix_sum]
    exact tsum_nonneg fun i => mul_nonneg (weight_pos p i) ((R.power_test K h i).nonneg _)
  · intro x
    have d : Growth (fun i => R.amp K^i*M) M (R.amp K) := fun i => by
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg a i) h.bnd),mul_comm]
    apply ((R.growth K h x).le_mix d a a p (fun i => (R.power_test K h i).upper x)).trans
    have e : (R.amp K-1)*(K.L*t) = R.L*t := by
      unfold amp
      have := K.pos
      field_simp
      ring
    rw [mix_sum,show (∑' i, weight (K.L*t) i * (R.amp K^i*M)) =
      mix (fun i => R.amp K^i) (K.L*t)*M by rw [mix_sum,←tsum_mul_right]; simp only [mul_assoc],
      mix_geometric,e]

theorem pow_lower (i : ℕ) (x : X) :
    (K.remain x)^i ≤ R.power K (fun _ => 1) i x := by
  induction i with
  | zero => simp [power]
  | succ i ih =>
    rw [power,step,pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (K.remain_test.nonneg x)).trans
      (le_add_of_nonneg_left (div_nonneg (integral_nonneg
        (R.power_test K test_one i).nonneg) K.pos.le))

theorem flow_deriv (h : Test f M) (ht : 0 ≤ t) (x : X) :
    HasDerivAt (fun u => R.flow K f u x)
      (R.act (R.flow K f t) x - K.exit x*R.flow K f t x) t := by
  apply ((R.growth K h x).mix_deriv (R.amp_pos K).le K.L t).congr_deriv
  have eq : mix (fun i => R.power K f (i+1) x) (K.L*t) =
      R.step K (R.flow K f t) x := by
    have a := (R.amp_pos K).le
    rw [← R.step_integral K (R.flow_test K h ht) x]
    unfold flow
    rw [mix_integral (R.power_test K h) a (mul_nonneg K.pos.le ht)]
    congr 1
    funext i
    rw [power,R.step_integral K (R.power_test K h i)]
  rw [eq]
  change K.L*(R.step K (R.flow K f t) x - R.flow K f t x) = _
  rw [step,remain]
  have := K.pos
  field_simp
  ring

def density (t : ℝ) := R.flow K (fun _ => 1) t

theorem lower (ht : 0 ≤ t) (x : X) :
    exp (-(K.exit x*t)) ≤ R.density K t x := by
  have a : Growth (fun i => K.remain x^i) 1 (K.remain x) :=
    fun i => by rw [abs_of_nonneg (pow_nonneg (K.remain_test.nonneg x) _),one_mul]
  have b := a.le_mix (R.growth K test_one x) (K.remain_test.nonneg _)
    (R.amp_pos K).le (mul_nonneg K.pos.le ht) (fun i => R.pow_lower K i x)
  rw [mix_geometric,show (K.remain x - 1)*(K.L*t) = -(K.exit x*t) by
    rw [remain]; have := K.pos; field_simp;ring] at b
  exact b

theorem density_pos (ht : 0 ≤ t) (x : X) : 0 < R.density K t x :=
  lt_of_lt_of_le (exp_pos _) (R.lower K ht x)

theorem density_test (ht : 0 ≤ t) : Test (R.density K t) (exp (R.L*t)) := by
  simpa only [mul_one,density] using R.flow_test K test_one ht

def adjust (t : ℝ) (x : X) := log (R.density K t x)+t*K.exit x

theorem adjust_zero (x : X) : R.adjust K 0 x = 0 := by simp [adjust,density,flow_zero]

theorem adjust_nn (ht : 0 ≤ t) (x : X) : 0 ≤ R.adjust K t x := by
  have a := Real.log_le_log (Real.exp_pos _) (R.lower K ht x)
  rw [Real.log_exp] at a
  unfold adjust
  linarith

theorem adjust_meas (ht : 0 ≤ t) : Measurable (R.adjust K t) :=
  (R.density_test K ht).measurable.log.add (measurable_const.mul K.exit_test.measurable)

theorem density_exp (ht : 0 ≤ t) (x : X) :
    R.density K t x = exp (R.adjust K t x - t*K.exit x) := by
  rw [adjust,add_sub_cancel_right,exp_log (R.density_pos K ht x)]

/-- Equation (8.2) in terms of the reversed rate kernel, already
including the initial Boltzmann exponent difference. -/
theorem adjust_deriv (ht : 0 ≤ t) (x : X) :
    HasDerivAt (fun u => R.adjust K u x)
      (∫ y, exp (R.adjust K t y - R.adjust K t x - t*(K.exit y - K.exit x)) ∂R.k x) t := by
  have d : HasDerivAt (fun u => R.density K u x)
      (R.act (R.density K t) x - K.exit x*R.density K t x) t := R.flow_deriv K test_one ht x
  have e (y : X) : exp (R.adjust K t y - R.adjust K t x - t*(K.exit y-K.exit x)) =
      R.density K t y / R.density K t x := by
    rw [R.density_exp K ht y,R.density_exp K ht x,←exp_sub]
    ring_nf
  have p := R.density_pos K ht x
  apply ((d.log p.ne').add ((hasDerivAt_id' t).mul_const (K.exit x))).congr_deriv
  simp_rw [e]
  rw [integral_div,act]
  field_simp
  ring

end Rate
end SunHu.Evo

