import Orient.Swap.Str.Gibbs
import Mathlib.Probability.ConditionalProbability

/-! Conditioning inside the finite energy set. All entropy losses are
with respect to the same unconditioned normalization. -/
noncomputable section
open MeasureTheory Set Filter Orient.Couple ProbabilityTheory
open scoped ENNReal
namespace Orient.Swap.Str

structure Gibbs (d : ℕ) where
  K : Vec d → ℝ
  Z : ℝ
  support : Set (Vec d)
  sm : MeasurableSet support
  km : Measurable K
  low : ∃ b, ∀ x ∈ support, b ≤ K x
  P : Measure (Vec d)
  prob : IsProbabilityMeasure P
  lp : MemLp id 2 P
  ki : Integrable K P
  q : Vec d → ℝ
  den : Density P q
  norm : (∫ x, q x) = 1
  feasible : ∀ᵐ x ∂P, x ∈ support
  eq : ∀ x ∈ support, q x = Real.exp (-K x-Z)

attribute [instance] Gibbs.prob

namespace Gibbs

variable {d : ℕ} (G : Gibbs d) {A B : Set (Vec d)}

lemma cond_ok (h : G.P A ≠ 0) :
    Integrable G.K (cond G.P A) ∧ ∀ᵐ z ∂cond G.P A, z ∈ G.support :=
  ⟨G.ki.restrict.smul_measure (ENNReal.inv_ne_top.mpr h),
    Measure.ae_smul_measure (ae_restrict_of_ae G.feasible) _⟩

lemma restricted (m : MeasurableSet A) : ∀ᵐ z ∂cond G.P A, z ∈ A :=
  Measure.ae_smul_measure (ae_restrict_mem m) _

lemma cond_density (m : MeasurableSet A) (h : G.P A ≠ 0) :
    Density (cond G.P A) (A.indicator fun x => (G.P.real A)⁻¹ * G.q x) := by
  refine ⟨(measurable_const.mul G.den.meas).indicator m,fun x => ?_,?_⟩
  · exact indicator_nonneg (fun y _ => mul_nonneg (by positivity) (G.den.nn y)) x
  have e : (fun x => ENNReal.ofReal (A.indicator (fun z => (G.P.real A)⁻¹ * G.q z) x)) =
      (G.P A)⁻¹ • A.indicator (fun x => ENNReal.ofReal (G.q x)) := by
    funext x
    by_cases hx : x ∈ A
    · rw [Pi.smul_apply,smul_eq_mul,indicator_of_mem hx,indicator_of_mem hx,
        ENNReal.ofReal_mul (by positivity),measureReal_def,← ENNReal.toReal_inv]
      rw [ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr h)]
    simp [hx]
  rw [e,withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr h),
    withDensity_indicator m,← restrict_withDensity m,← G.den.eq,ProbabilityTheory.cond]

lemma cond_entropy (m : MeasurableSet A) (h : G.P A ≠ 0) :
    HasEntropy (cond G.P A)
      ((∫ x, G.K x ∂cond G.P A) + G.Z + Real.log (G.P.real A)) := by
  have := cond_isProbabilityMeasure h
  have i := (G.cond_ok h).1
  have b := G.cond_density m h
  have a : 0 < G.P.real A := ENNReal.toReal_pos h (measure_ne_top _ _)
  have e : (fun z => Real.log (A.indicator (fun x => (G.P.real A)⁻¹*G.q x) z)) =ᵐ[cond G.P A]
      fun z => -G.K z - (G.Z+Real.log (G.P.real A)) := by
    filter_upwards [G.restricted m,(G.cond_ok h).2] with z hz v
    rw [indicator_of_mem hz,G.eq _ v,Real.log_mul (by positivity) (by positivity),Real.log_inv,
      Real.log_exp]
    ring
  refine ⟨this,(G.lp.restrict A).smul_measure (ENNReal.inv_ne_top.mpr h),
    _,b.meas,b.nn,b.eq,(i.neg.sub (integrable_const _)).congr e.symm,?_⟩
  erw [integral_congr_ae e,integral_sub i.neg (integrable_const _),integral_neg,integral_const,
    probReal_univ,one_smul]
  ring

lemma conditional_bound (h : (1:ℝ)/2 ≤ G.P.real A)
    {f : Vec d → ℝ} (i : Integrable f G.P) (n : ∀ x, 0 ≤ f x) :
    (∫ x, f x ∂cond G.P A) ≤ 2*∫ x, f x ∂G.P := by
  rw [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  have a : (G.P.real A)⁻¹ ≤ 2 := by
    exact (inv_anti₀ (by norm_num : (0:ℝ) < 1/2) h).trans_eq (by norm_num)
  exact mul_le_mul a (integral_mono_measure Measure.restrict_le_self (.of_forall n) i)
    (integral_nonneg n) (by norm_num)

def Strong (c : ℝ) :=
  ∀ x ∈ G.support, ∀ y ∈ G.support, let m := interpolate (1/2) (x,y)
    m ∈ G.support ∧ G.K m ≤ (G.K x+G.K y)/2-(4*c)/8*‖x-y‖^2

def reference {V : Finset Lattice} {M c : ℝ} (L : Laws V M) (conv : G.Strong c)
    (read : Vec d → Concrete.Patch) (meas : Measurable read)
    (dom : ∀ x y, diff V (read x,read y) ≤ ‖x-y‖^2)
    (m : MeasurableSet A) (h : (1:ℝ)/2 ≤ G.P.real A)
    (eq : (cond G.P A).map read = L.ideal) : Reference L c G.Z := by
  have e : G.P A ≠ 0 := fun z => by simp [measureReal_def,z] at h; norm_num at h
  refine ⟨d,read,meas,dom,G.support,G.sm,G.K,G.km,G.low,conv,G.q,G.den.nn,G.norm,G.eq,
    cond G.P A,_,G.cond_entropy m e,(G.cond_ok e).2,(G.cond_ok e).1,eq,?_⟩
  have g := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) h
  rw [one_div,Real.log_inv] at g
  linarith

end Gibbs
end Orient.Swap.Str
