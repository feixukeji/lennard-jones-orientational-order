import SunHu.EvoWalk

/-! Uniformized coupling at time t. Real jumps have a compensator
given by the integral of the actual state-dependent rate. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal
noncomputable section
namespace SunHu.Evo
variable {X : Type*} [MeasurableSpace X]

theorem Test.comp {Y : Type*} [MeasurableSpace Y] {f : X → ℝ} {M : ℝ} (h : Test f M)
    {g : Y → X} (m : Measurable g) : Test (fun y => f (g y)) M :=
  ⟨h.measurable.comp m,fun _ => h.nonneg _,fun _ => h.upper _,h.bnd⟩

namespace Rate
variable (K : Rate X) (μ : Measure X) {f : X → ℝ} {M t : ℝ}

def trace (t : ℝ) : Measure (Aug X) :=
  Measure.sum fun n : ℕ => ENNReal.ofReal (weight (K.L*t) n) • K.walk μ n

def law (t : ℝ) := (K.trace μ t).map last

theorem preserve {P : Aug X → Prop} (m : MeasurableSet {a | P a})
    (init : ∀ᵐ x ∂μ, P (start x))
    (jump : ∀ a, P a → ∀ᵐ y ∂K.k (last a), P (record a y)) (t : ℝ) :
    ∀ᵐ a ∂K.trace μ t, P a := by
  have h := K.invariant μ (P:=fun _ => P) (fun _ => m) init
    (fun _ _ h => h) (fun _ => jump)
  rw [ae_iff,trace,Measure.sum_apply _ (show MeasurableSet {a | ¬P a} from m.compl)]
  simp only [Measure.smul_apply,smul_eq_mul,
    fun n => ae_iff.mp (h n),mul_zero,tsum_zero]

theorem trace_integral {g : Aug X → ℝ} (ht : 0 ≤ t) (i : Integrable g (K.trace μ t)) :
    ∫ a, g a ∂K.trace μ t = mix (fun n => ∫ a, g a ∂K.walk μ n) (K.L*t) := by
  rw [trace,integral_sum_measure i,mix_sum]
  exact tsum_congr fun n => by
    rw [integral_smul_measure,ENNReal.toReal_ofReal (weight_pos (mul_nonneg K.pos.le ht) _),smul_eq_mul]

variable [IsProbabilityMeasure μ]

theorem trace_prob (ht : 0 ≤ t) : IsProbabilityMeasure (K.trace μ t) := by
  refine ⟨?_⟩
  rw [trace,Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (weight_pos (mul_nonneg K.pos.le ht))
    (weight_sum _).summable,(weight_sum _).tsum_eq,ENNReal.ofReal_one]

theorem law_prob (ht : 0 ≤ t) : IsProbabilityMeasure (K.law μ t) := by
  let := K.trace_prob μ ht
  exact ⟨by rw [law,Measure.map_apply m_last MeasurableSet.univ,preimage_univ,measure_univ]⟩

theorem walk_last (h : Test f M) (n : ℕ) :
    (∫ a, f (last a) ∂K.walk μ (n+1)) = ∫ a, K.step K f (last a) ∂K.walk μ n := by
  rw [walk,bind_integral K.tag _ ((h.comp m_last).int (K.walk μ (n+1)))]
  exact integral_congr_ae (ae_of_all _ fun a => K.tag_last a h)

theorem walk_first (h : Test f M) (n : ℕ) :
    (∫ a, f a.1 ∂K.walk μ n) = ∫ x, f x ∂μ := by
  induction n with
  | zero =>
    rw [walk,integral_map (f:=fun a : Aug X => f a.1) m_start.aemeasurable (h.measurable.comp measurable_fst).aestronglyMeasurable]
    rfl
  | succ n ih =>
    rw [walk,bind_integral K.tag _ ((h.comp measurable_fst).int (K.walk μ (n+1))),←ih]
    apply integral_congr_ae
    refine ae_of_all _ fun a => ?_
    dsimp only
    rw [tag_integral K a (f:=fun b => f b.1) (h.measurable.comp measurable_fst)
      (show Integrable (fun b => f (record a b).1) _ from integrable_const (f a.1))]
    change ((∫ _y, f a.1 ∂K.k (last a))/K.L+_) = _
    rw [integral_const,smul_eq_mul,remain,exit]
    ring

theorem first (ht : 0 ≤ t) : (K.trace μ t).map Prod.fst = μ := by
  let := K.trace_prob μ ht
  ext B b
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [←measureReal_def,←measureReal_def,←integral_indicator_one b,←integral_indicator_one b,
    integral_map measurable_fst.aemeasurable (measurable_one.indicator b).aestronglyMeasurable,
    trace_integral K μ ht ((Test.comp (test_set b) measurable_fst).int _)]
  simp_rw [K.walk_first μ (test_set b)]
  exact mix_const _ _

def avg (f : X → ℝ) (i : ℕ) := ∫ a, f (last a) ∂K.walk μ i

theorem avg_test (h : Test f M) (i : ℕ) : 0 ≤ K.avg μ f i ∧ K.avg μ f i ≤ M :=
  (h.comp m_last).integral _

theorem avg_growth (h : Test f M) : Growth (K.avg μ f) M 1 := by
  intro n
  obtain ⟨a,b⟩ := K.avg_test μ h n
  rw [one_pow,mul_one,abs_of_nonneg a]
  exact b

theorem law_expectation (h : Test f M) (ht : 0 ≤ t) :
    (∫ x, f x ∂K.law μ t) = mix (K.avg μ f) (K.L*t) := by
  let := K.trace_prob μ ht
  rw [law,integral_map m_last.aemeasurable h.measurable.aestronglyMeasurable]
  exact K.trace_integral μ ht ((h.comp m_last).int _)

omit [IsProbabilityMeasure μ] in
theorem avg_zero (h : Test f M) :
    K.avg μ f 0 = ∫ x, f x ∂μ := by
  rw [avg,walk,integral_map (f:=fun a : Aug X => f (last a)) m_start.aemeasurable (h.measurable.comp m_last).aestronglyMeasurable]
  rfl

/-- The weak forward equation. The scalar Poisson series also gives
an analytic extension through time zero. -/
theorem forward (h : Test f M) (ht : 0 ≤ t) :
    HasDerivAt (fun u => mix (K.avg μ f) (K.L*u))
      (∫ x, (∫ y, f y - f x ∂K.k x) ∂K.law μ t) t := by
  apply ((K.avg_growth μ h).mix_deriv zero_le_one K.L t).congr_deriv
  rw [show (fun i => K.avg μ f (i+1)) = K.avg μ (K.step K f) from
    funext fun _ => K.walk_last μ h _,← K.law_expectation μ (K.markov_test h) ht,
    ← K.law_expectation μ h ht]
  let := K.law_prob μ ht
  rw [←integral_sub ((K.markov_test h).int _) (h.int _),←integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [integral_sub (h.int _) (integrable_const _),integral_const,smul_eq_mul,step,remain,act,exit]
  have := K.pos
  field_simp
  ring


def expected (n : ℕ) := ∫ a, jumps a ∂K.walk μ n

theorem expected_range (n : ℕ) : 0 ≤ K.expected μ n ∧ K.expected μ n ≤ (n:ℝ) := by
  refine ⟨integral_nonneg (fun _ => Nat.cast_nonneg _),?_⟩
  simpa [expected] using integral_mono_ae (K.jumps_int μ n)
    (integrable_const (n:ℝ)) (K.jumps_le μ n)

theorem expected_growth : Growth (K.expected μ) 1 2 := by
  intro n
  rw [abs_of_nonneg (K.expected_range μ n).1,one_mul]
  exact (K.expected_range μ n).2.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le)

theorem expected_zero : K.expected μ 0 = 0 := by
  have h := K.expected_range μ 0
  simpa using le_antisymm h.2 (by simpa using h.1)

theorem expected_succ (n : ℕ) : K.expected μ (n+1) =
    K.expected μ n + K.avg μ K.exit n/K.L := by
  have f : Integrable (fun a => K.exit (last a)/K.L) (K.walk μ n) :=
    ((K.exit_test.comp m_last).int _).div_const _
  have e : (∫ a, jumps a ∂K.walk μ (n+1)) =
      ∫ a, jumps a + K.exit (last a)/K.L ∂K.walk μ n := by
    rw [walk,bind_integral K.tag _ (K.jumps_int μ (n+1))]
    exact integral_congr_ae (ae_of_all _ K.tag_jumps)
  rw [expected,e,integral_add (K.jumps_int μ n) f,integral_div]
  rfl

theorem count_integrable (ht : 0 ≤ t) : Integrable jumps (K.trace μ t) := by
  apply integrable_sum_measure (fun n => (K.jumps_int μ n).smul_measure
    (ENNReal.ofReal_ne_top (r:=weight (K.L*t) n)))
  apply (K.expected_growth μ |>.weighted (by norm_num) (K.L*t)).congr
  intro n
  simp only [integral_smul_measure,ENNReal.toReal_ofReal
    (weight_pos (mul_nonneg K.pos.le ht) _),smul_eq_mul,
    Real.norm_of_nonneg (show 0 ≤ jumps _ from Nat.cast_nonneg _)]
  rfl

def count (t : ℝ) := mix (K.expected μ) (K.L*t)

theorem count_eq (ht : 0 ≤ t) : K.count μ t = ∫ a, jumps a ∂K.trace μ t :=
  (K.trace_integral μ ht (K.count_integrable μ ht)).symm

theorem count_zero : K.count μ 0 = 0 := by rw [count,mul_zero,mix_zero,expected_zero]

theorem compensation (ht : 0 ≤ t) :
    HasDerivAt (K.count μ) (∫ x, K.exit x ∂K.law μ t) t := by
  have a := K.expected_growth μ
  have s := a.weighted (by norm_num : (0:ℝ) ≤ 2) (K.L*t)
  have b := (K.avg_growth μ K.exit_test).weighted zero_le_one (K.L*t)
  apply (a.mix_deriv (by norm_num) K.L t).congr_deriv
  have u := K.pos
  rw [K.law_expectation μ K.exit_test ht,mix_sum,mix_sum,mix_sum]
  simp_rw [K.expected_succ μ,mul_add,←mul_div_assoc]
  rw [s.tsum_add (b.div_const _),tsum_div_const]
  field_simp
  ring

/-- Integrate the actual rate up to time one. The uniformizing
clock rate need not be close to the expected jump rate. -/
theorem count_le {δ : ℝ} (h : ∀ t ∈ Ioo (0:ℝ) 1, (∫ x, K.exit x ∂K.law μ t) ≤ δ) :
    (∫ a, jumps a ∂K.trace μ 1) ≤ δ := by
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope (K.count μ)
    (fun t => ∫ x, K.exit x ∂K.law μ t) zero_lt_one
    (fun _ u => (K.compensation μ u.1).continuousAt.continuousWithinAt)
    (fun _ u => K.compensation μ u.1.le)
  rw [K.count_zero μ,sub_zero,sub_zero,div_one,K.count_eq μ zero_le_one] at e
  exact e ▸ h t ht

end Rate
end SunHu.Evo

