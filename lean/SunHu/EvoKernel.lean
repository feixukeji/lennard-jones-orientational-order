import SunHu.EvoSeries
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! §8.1. Bounded positive jump kernels on arbitrary measurable state
spaces. The uniformizing Poisson clock has rate L. The probability
of an actual jump depends on the present state. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal
noncomputable section
namespace SunHu.Evo

variable {X : Type*} [MeasurableSpace X]

structure Test (f : X → ℝ) (M : ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  upper : ∀ x, f x ≤ M
  bnd : 0 ≤ M

variable {f g : X → ℝ} {M B : ℝ}

theorem Test.abs_le (h : Test f M) (x) : |f x| ≤ M := by
  rw [abs_of_nonneg (h.nonneg x)]; exact h.upper x

theorem Test.int (h : Test f M) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ :=
  (integrable_const M).mono' h.measurable.aestronglyMeasurable (ae_of_all _ (h.abs_le))

theorem Test.mul (h : Test f M) (k : Test g B) : Test (fun x => f x * g x) (M*B) :=
  ⟨h.measurable.mul k.measurable,fun x => mul_nonneg (h.nonneg x) (k.nonneg x),
    fun x => mul_le_mul (h.upper x) (k.upper x) (k.nonneg _) h.bnd,mul_nonneg h.bnd k.bnd⟩

theorem Test.integral (h : Test f M) (μ : Measure X) [IsProbabilityMeasure μ] :
    0 ≤ ∫ x, f x ∂μ ∧ (∫ x, f x ∂μ) ≤ M :=
  ⟨integral_nonneg h.nonneg, by
    simpa using integral_mono (h.int μ) (integrable_const M) h.upper⟩

theorem test_one : Test (fun _ : X => (1:ℝ)) 1 :=
  ⟨measurable_const,fun _ => zero_le_one,fun _ => le_rfl,zero_le_one⟩

theorem test_set {A : Set X} (m : MeasurableSet A) : Test (A.indicator 1) 1 :=
  ⟨measurable_one.indicator m,fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _,
    fun x => by by_cases e : x ∈ A <;> simp [e],zero_le_one⟩

structure Rate (X : Type*) [MeasurableSpace X] where
  k : Kernel X X
  L : ℝ
  pos : 0 < L
  bound : ∀ x, k x univ ≤ ENNReal.ofReal L

namespace Rate
variable (R K : Rate X)

instance : IsFiniteKernel R.k := ⟨_,ENNReal.ofReal_lt_top,R.bound⟩
def exit (x : X) := (R.k x).real univ
def remain (x : X) := 1-R.exit x/R.L
def act (f : X → ℝ) (x : X) := ∫ y, f y ∂R.k x

theorem exit_test : Test R.exit R.L :=
  ⟨(R.k.measurable_coe MeasurableSet.univ).ennreal_toReal,
    fun _ => measureReal_nonneg,fun x => by
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (R.bound x)).trans
        (ENNReal.toReal_ofReal R.pos.le).le, R.pos.le⟩

theorem remain_test : Test R.remain 1 := by
  refine ⟨measurable_const.sub (R.exit_test.measurable.div_const _), ?_, ?_, zero_le_one⟩
  · intro x
    exact sub_nonneg.mpr ((div_le_one R.pos).mpr (R.exit_test.upper x))
  · exact fun x => sub_le_self _ (div_nonneg (R.exit_test.nonneg _) R.pos.le)

theorem act_test (h : Test f M) : Test (R.act f) (R.L*M) := by
  refine ⟨h.measurable.stronglyMeasurable.integral_kernel.measurable,
    fun _ => integral_nonneg h.nonneg,?_,mul_nonneg R.pos.le h.bnd⟩
  intro x
  apply (integral_mono (h.int _) (integrable_const M) h.upper).trans
  rw [integral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (R.exit_test.upper x) h.bnd

theorem act_one (x : X) : R.act (fun _ => 1) x = R.exit x := by
  simp [act,exit]

/-- Incoming kernel R, virtual jumps determined by the exit rate of K. -/
def pad : Kernel X X :=
  ⟨fun x => ENNReal.ofReal K.L⁻¹ • R.k x + ENNReal.ofReal (K.remain x) • Measure.dirac x, by
    apply Measure.measurable_of_measurable_coe
    intro A m
    simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul]
    exact (measurable_const.mul (R.k.measurable_coe m)).add
      (K.remain_test.measurable.ennreal_ofReal.mul
        ((Measure.measurable_coe m).comp Measure.measurable_dirac))⟩

theorem pad_apply (x : X) : R.pad K x = ENNReal.ofReal K.L⁻¹ • R.k x +
    ENNReal.ofReal (K.remain x) • Measure.dirac x := rfl

theorem pad_mass (x : X) :
    R.pad K x univ = ENNReal.ofReal (R.exit x / K.L + K.remain x) := by
  rw [pad_apply,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    smul_eq_mul,smul_eq_mul,measure_univ (μ:=Measure.dirac x),mul_one,
    ENNReal.ofReal_add (div_nonneg (R.exit_test.nonneg _) K.pos.le)
      (K.remain_test.nonneg _),div_eq_inv_mul,ENNReal.ofReal_mul (inv_pos.mpr K.pos).le,
    exit,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

instance pad_finite : IsFiniteKernel (R.pad K) := by
  refine ⟨ENNReal.ofReal (R.L/K.L+1),ENNReal.ofReal_lt_top,fun x => ?_⟩
  rw [pad_mass]
  exact ENNReal.ofReal_le_ofReal (add_le_add
    (div_le_div_of_nonneg_right (R.exit_test.upper _) K.pos.le) (K.remain_test.upper x))

instance pad_markov : IsMarkovKernel (K.pad K) := by
  refine ⟨fun x => ⟨?_⟩⟩
  simp [pad_mass,remain]

def step (f : X → ℝ) (x : X) := R.act f x/K.L + K.remain x * f x

theorem step_integral (h : Test f M) (x : X) :
    ∫ y, f y ∂R.pad K x = R.step K f x := by
  rw [pad_apply,integral_add_measure ((h.int _).smul_measure ENNReal.ofReal_ne_top)
    ((h.int _).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    smul_eq_mul,smul_eq_mul,ENNReal.toReal_ofReal (inv_pos.mpr K.pos).le,
    ENNReal.toReal_ofReal (K.remain_test.nonneg _),integral_dirac' _ _ h.measurable.stronglyMeasurable,
    step,div_eq_inv_mul,act]

theorem step_test (h : Test f M) : Test (R.step K f) ((R.L/K.L+1)*M) := by
  have a := R.act_test h
  have r := K.remain_test
  have b := div_nonneg R.pos.le K.pos.le
  refine ⟨(a.measurable.div_const _).add (r.measurable.mul h.measurable),
    fun _ => add_nonneg (div_nonneg (a.nonneg _) K.pos.le)
      (mul_nonneg (r.nonneg _) (h.nonneg _)),?_,mul_nonneg (by linarith) h.bnd⟩
  intro x
  rw [step,add_mul,div_mul_eq_mul_div]
  exact add_le_add (div_le_div_of_nonneg_right (a.upper _) K.pos.le)
    (mul_le_mul (r.upper _) (h.upper _) (h.nonneg x) zero_le_one)

theorem markov_test (h : Test f M) : Test (K.step K f) M := by
  have a := K.step_test K h
  refine ⟨a.measurable,a.nonneg,fun x => ?_,h.bnd⟩
  rw [←step_integral K K h]
  exact (h.integral _).2

end Rate
end SunHu.Evo

