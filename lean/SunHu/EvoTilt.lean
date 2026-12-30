import SunHu.EvoUnique

/-! A direct bound for the charge of §9.1 by exponential tilting.
It only uses the order-zero *initial* incoming bound, without an
assumption about the regularity of the evolving log correction. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal
noncomputable section
namespace SunHu.Evo
variable {X : Type*} [MeasurableSpace X]

def marked (f : X → ℝ) (a : Aug X) := exp (jumps a) * f (last a)

theorem marked_meas {f : X → ℝ} (m : Measurable f) :
    Measurable (marked f) := m_jumps.exp.mul (m.comp m_last)

namespace Rate
variable (K : Rate X) (μ : Measure X) {f : X → ℝ} {M : ℝ}

def tilted (f : X → ℝ) (x : X) :=
  exp 1 * K.act f x / K.L + K.remain x * f x

theorem tilted_test (h : Test f M) :
    Test (K.tilted f) ((exp 1+1)*M) := by
  have a := K.act_test h
  have q := K.remain_test
  have k := K.pos
  have c := h.bnd
  refine ⟨((measurable_const.mul a.measurable).div_const _).add
    (q.measurable.mul h.measurable),fun x => add_nonneg
    (div_nonneg (mul_nonneg (exp_pos _).le (a.nonneg _)) k.le)
    (mul_nonneg (q.nonneg _) (h.nonneg _)),?_,by positivity⟩
  intro x
  rw [tilted,add_mul]
  apply add_le_add _ (mul_le_mul (q.upper _) (h.upper _) (h.nonneg _) zero_le_one)
  apply (div_le_iff₀ k).mpr
  exact (mul_le_mul_of_nonneg_left (a.upper _) (exp_pos _).le).trans (le_of_eq (by ring))

theorem tag_tilted (h : Test f M) (a : Aug X) :
    ∫ b, marked f b ∂K.tag a = marked (K.tilted f) a := by
  have e : (fun y => marked f (record a y)) = fun y => exp (jumps a+1) * f y := by
    funext y; simp [marked,last,record,jumps]
  rw [K.tag_integral a (marked_meas h.measurable) (by rw [e]; exact (h.int _).const_mul _),
    e,integral_const_mul,exp_add]
  unfold marked tilted act
  ring

variable [IsProbabilityMeasure μ]

theorem marked_int (h : Test f M) (n : ℕ) :
    Integrable (marked f) (K.walk μ n) := by
  apply (integrable_const (exp n*M)).mono' (marked_meas h.measurable).aestronglyMeasurable
  filter_upwards [K.jumps_le μ n] with a ha
  rw [marked,Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (h.nonneg _))]
  exact mul_le_mul (exp_le_exp.mpr ha) (h.upper _) (h.nonneg _) (exp_pos _).le

theorem next_tilted (h : Test f M) (n : ℕ) :
    (∫ a, marked f a ∂K.walk μ (n+1)) = ∫ a, marked (K.tilted f) a ∂K.walk μ n := by
  rw [walk,bind_integral K.tag _ (K.marked_int μ h (n+1))]
  exact integral_congr_ae (ae_of_all _ (K.tag_tilted h))

end Rate
namespace Dual
variable {μ : Measure X} [IsProbabilityMeasure μ] {K R : Rate X} (h : Dual μ K R)
include h

theorem tilt_one {f : X → ℝ} {M : ℝ} (a : Test f M) :
    (∫ x, K.tilted f x ∂μ) ≤ (exp 1 * R.L / K.L+1) * ∫ x, f x ∂μ := by
  have eq : (∫ x, K.act f x ∂μ) = ∫ x, f x * R.exit x ∂μ := by
    simpa only [Rate.act_one,one_mul] using h test_one a
  have j : (∫ x, K.act f x ∂μ) ≤ R.L * ∫ x, f x ∂μ := by
    rw [eq,←integral_const_mul]
    apply integral_mono ((a.mul R.exit_test).int _) ((a.int _).const_mul _)
    exact fun x => by
      change f x * R.exit x ≤ R.L*f x
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (R.exit_test.upper x) (a.nonneg _)
  have b := K.remain_test
  have e : (∫ x, K.remain x*f x ∂μ) ≤ ∫ x, f x ∂μ := by
    apply integral_mono ((b.mul a).int _) (a.int _)
    exact fun x => mul_le_of_le_one_left (a.nonneg x) (b.upper x)
  unfold Rate.tilted
  rw [integral_add ((((K.act_test a).int μ).const_mul _).div_const _) ((b.mul a).int μ),
      integral_div,integral_const_mul,add_mul,one_mul]
  apply add_le_add _ e
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left j (exp_pos 1).le) K.pos.le).trans
  exact le_of_eq (by ring)

theorem tilt_iterated (n : ℕ) {f : X → ℝ} {M : ℝ} (a : Test f M) :
    (∫ x, marked f x ∂K.walk μ n) ≤
      (exp 1 * R.L / K.L+1)^n * ∫ x, f x ∂μ := by
  induction n generalizing f M with
  | zero =>
    rw [Rate.walk,integral_map m_start.aemeasurable (marked_meas a.measurable).aestronglyMeasurable]
    simp [marked,jumps,last,start]
  | succ i ih =>
    rw [K.next_tilted μ a i]
    apply (ih (K.tilted_test a)).trans
    rw [pow_succ,mul_assoc]
    have := R.pos
    have := K.pos
    exact mul_le_mul_of_nonneg_left (h.tilt_one a) (by positivity)

theorem exp_count (n : ℕ) :
    (∫ a, exp (jumps a) ∂K.walk μ n) ≤ (exp 1 * R.L / K.L+1)^n := by
  simpa [marked] using h.tilt_iterated n test_one


theorem exp_integrable {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun a => exp (jumps a)) (K.trace μ t) := by
  have i (n : ℕ) : Integrable (fun a => exp (jumps a)) (K.walk μ n) := by
    have h : Integrable (fun x => marked (fun _ => 1) x) (K.walk μ n) := K.marked_int μ test_one n
    simpa only [marked,mul_one] using h
  apply integrable_sum_measure (fun n => (i n).smul_measure
    (ENNReal.ofReal_ne_top (r:=weight (K.L*t) n)))
  let B := exp 1 * R.L / K.L + 1
  have l := K.pos
  have p := R.pos
  have b : 0 ≤ B := by unfold B; positivity
  have a : Growth (fun n => B^n) 1 B := fun n => by rw [abs_of_nonneg (pow_nonneg b n),one_mul]
  apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) _
    (a.weighted b (K.L*t))
  intro n
  simp only [integral_smul_measure,ENNReal.toReal_ofReal
    (weight_pos (mul_nonneg l.le ht) _),smul_eq_mul,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (h.exp_count n) (weight_pos (mul_nonneg l.le ht) _)

theorem exp_limit {t : ℝ} (ht : 0 ≤ t) :
    (∫ a, exp (jumps a) ∂K.trace μ t) ≤ exp (exp 1*R.L*t) := by
  rw [K.trace_integral μ ht (h.exp_integrable ht)]
  let B := exp 1 * R.L / K.L + 1
  have l := K.pos
  have p := R.pos
  have b : 0 ≤ B := by unfold B; positivity
  have a : Growth (fun n => B^n) 1 B := fun n => by rw [abs_of_nonneg (pow_nonneg b n),one_mul]
  have f : Growth (fun i => ∫ a, exp (jumps a) ∂K.walk μ i) 1 B := by
    intro i
    rw [abs_of_nonneg (integral_nonneg fun _ => (exp_pos _).le),one_mul]
    exact h.exp_count i
  apply (f.le_mix a b b (mul_nonneg l.le ht) h.exp_count).trans
  rw [mix_geometric]
  exact le_of_eq (congrArg exp (by unfold B;field_simp;ring))

/-- The real jump count is controlled directly by the reversed rate
at the initial law, even for arbitrarily large uniformization clocks. -/
theorem count_from_initial {t : ℝ} (ht : 0 ≤ t) :
    (∫ a, jumps a ∂K.trace μ t) ≤ exp 1*R.L*t := by
  let P := K.trace μ t
  let b := exp 1*R.L*t
  let : IsProbabilityMeasure P := K.trace_prob μ ht
  have a : Integrable jumps P := K.count_integrable μ ht
  have g := (h.exp_integrable ht).div_const (exp b)
  have e (x : Aug X) : jumps x-b+1 ≤ exp (jumps x)/exp b := by
    rw [←exp_sub]
    exact add_one_le_exp _
  have k := integral_mono ((a.sub (integrable_const b)).add (integrable_const 1)) g e
  change (∫ x, jumps x-b+1 ∂P) ≤ ∫ x, exp (jumps x)/exp b ∂P at k
  rw [integral_div,integral_add (show Integrable (fun x => jumps x-b) P from a.sub (integrable_const b)) (integrable_const 1)] at k
  simp only [integral_sub a (integrable_const b),integral_const,probReal_univ,
    smul_eq_mul,one_mul] at k
  have y : (∫ x, exp (jumps x) ∂P)/exp b ≤ 1 := (div_le_one (exp_pos _)).mpr (h.exp_limit ht)
  change (∫ a, jumps a ∂P) ≤ b
  linarith

end Dual
end SunHu.Evo

