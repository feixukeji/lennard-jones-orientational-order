import SunHu.Assembly
import SunHu.Bits
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! §5.3. Free coordinates need not be discrete. The bit assignment is
integrated only on the support of a record. Logarithms of individual
vanishing probabilities are never estimated. -/
open MeasureTheory Real Finset
open scoped Classical
noncomputable section
namespace SunHu.Defect

variable {ι : Type*} [Fintype ι]

/-- A record at fixed lifted positions. mask includes any hard
restriction to the record and the short-distance factors h₀. Base is
the smooth exponent at zero bits, omitting the chemical potential. -/
structure BitFibre (ι : Type*) [Fintype ι] where
  gate : ι → ℝ
  survival : ι → ℝ
  gate_range : ∀ i, gate i ∈ Set.Icc (0:ℝ) 1
  survival_range : ∀ i, survival i ∈ Set.Icc (0:ℝ) 1
  mask : (ι → Bool) → ℝ
  mask_range : ∀ σ, mask σ ∈ Set.Icc (0:ℝ) 1
  base : ℝ
  correction : (ι → Bool) → ℝ
  exits : (ι → Bool) → ℝ
  wall : ι → ℝ
  deep : Finset ι
  reserved : Finset ι
  disjoint : Disjoint deep reserved
  plateau : ∀ i ∈ deep ∪ reserved, gate i = 1 ∧ survival i = exp (-wall i)
  fixed : ∀ σ, 0 < mask σ → 0 < Bits.prob gate survival σ →
    ∀ i ∈ deep ∪ reserved, σ i = false

namespace BitFibre
variable (b : BitFibre ι)

def exponent (σ : ι → Bool) := b.base + b.correction σ - b.exits σ
def weight (σ : ι → Bool) := Bits.prob b.gate b.survival σ * b.mask σ * exp (b.exponent σ)
def mass := ∑ σ, b.weight σ
def score := b.base - ∑ i ∈ b.deep, b.wall i
def law (σ : ι → Bool) := b.weight σ / b.mass
def charge (σ : ι → Bool) := b.exits σ + ∑ i ∈ b.reserved, b.wall i

theorem prob_nn (σ) : 0 ≤ Bits.prob b.gate b.survival σ :=
  prod_nonneg (fun _ _ => Bits.nn (b.gate_range _) (b.survival_range _) _)

theorem weight_nn (σ) : 0 ≤ b.weight σ :=
  mul_nonneg (mul_nonneg (b.prob_nn σ) (b.mask_range σ).1) (exp_pos _).le

theorem mass_nn : 0 ≤ b.mass := sum_nonneg (fun _ _ => b.weight_nn _)
theorem law_nn (σ) : 0 ≤ b.law σ := div_nonneg (b.weight_nn σ) b.mass_nn

theorem normalization (h : 0 < b.mass) : ∑ σ, b.law σ = 1 := by
  unfold law
  rw [←sum_div]
  exact div_self h.ne'

theorem support {σ : ι → Bool} (h : 0 < b.law σ) :
    0 < b.weight σ ∧ 0 < Bits.prob b.gate b.survival σ ∧ 0 < b.mask σ := by
  have w : 0 < b.weight σ :=
    lt_of_le_of_ne (b.weight_nn σ) fun z => by
      unfold law at h
      rw [←z,zero_div] at h
      exact (lt_irrefl _) h
  refine ⟨w,lt_of_le_of_ne (b.prob_nn σ) ?_,lt_of_le_of_ne (b.mask_range σ).1 ?_⟩
  · intro z
    simp [weight,←z] at w
  · intro z
    simp [weight,←z] at w

/-- Log-partition identity on the actual (possibly sparse) bit law. -/
theorem entropy_identity (h : 0 < b.mass) :
    log b.mass = Bits.entropy b.law + ∑ σ, b.law σ * log (b.weight σ) := by
  have e (σ) (_ : σ ∈ (univ : Finset (ι → Bool))) :
      b.law σ * log (b.weight σ) =
      b.law σ * log (b.law σ) + b.law σ * log b.mass := by
    rcases (b.law_nn σ).eq_or_lt with z|p
    · simp [←z]
    have w := (b.support p).1
    rw [law,Real.log_div w.ne' h.ne']
    ring
  rw [sum_congr rfl e,sum_add_distrib,←sum_mul,b.normalization h,Bits.entropy]
  ring

/-- The active wall terms separate exactly into the deep and reserved
sums. All expectation weights are those of the actual assignment law. -/
theorem log_le (h : 0 < b.mass) :
    log b.mass ≤ b.score + ∑ σ, b.law σ * (b.correction σ - b.charge σ) := by
  have bit := Bits.forced b.gate_range b.survival_range b.law_nn (b.normalization h)
    (fun _ a => (b.support a).2.1) _ b.plateau
    (fun _ a => b.fixed _ (b.support a).2.2 (b.support a).2.1)
  rw [sum_union b.disjoint] at bit
  have a (σ) (_ : σ ∈ (univ : Finset (ι → Bool))) :
      b.law σ * log (b.weight σ) ≤
        b.law σ * log (Bits.prob b.gate b.survival σ) +
        b.law σ * (b.base + ∑ i ∈ b.reserved, b.wall i) +
        b.law σ * (b.correction σ - b.charge σ) := by
    rcases (b.law_nn σ).eq_or_lt with z|p
    · simp [←z]
    obtain ⟨_,k,m⟩ := b.support p
    have q : log (b.mask σ) ≤ 0 := Real.log_nonpos m.le (b.mask_range σ).2
    conv_lhs =>
      rhs
      rw [weight,Real.log_mul (mul_pos k m).ne' (exp_pos _).ne', Real.log_mul k.ne' m.ne',
        log_exp,exponent]
    unfold charge
    linarith [mul_nonpos_of_nonneg_of_nonpos p.le q]
  have g := sum_le_sum a
  rw [sum_add_distrib,sum_add_distrib,←sum_mul,b.normalization h] at g
  rw [b.entropy_identity h,score]
  linarith

theorem uniform_charge (h : 0 < b.mass) {cost debit : ℝ}
    (corr : ∀ σ, 0 < b.weight σ → b.correction σ ≤ cost)
    (paid : ∀ σ, 0 < b.weight σ → debit ≤ b.charge σ) :
    log b.mass ≤ b.score + (cost-debit) := by
  apply (b.log_le h).trans
  apply add_le_add_right
  have g (σ) (_ : σ ∈ (univ : Finset (ι → Bool))) :
      b.law σ * (b.correction σ - b.charge σ) ≤ b.law σ * (cost-debit) := by
    rcases (b.law_nn σ).eq_or_lt with z|p
    · simp [←z]
    have w := (b.support p).1
    exact mul_le_mul_of_nonneg_left (sub_le_sub (corr _ w) (paid _ w)) p.le
  simpa only [←sum_mul,b.normalization h,one_mul] using sum_le_sum g

end BitFibre


/-- Free coordinates in one record, integrated relative to a finite
background volume. The score may tend to minus infinity at a wall. -/
structure Slice (Ω ι : Type*) [MeasurableSpace Ω] [Fintype ι] where
  fibre : Ω → BitFibre ι
  measurable : ∀ σ, Measurable (fun x => (fibre x).weight σ)
  score_meas : Measurable (fun x => (fibre x).score)
  score_upper : ∃ C : ℝ, ∀ x, (fibre x).score ≤ C
  weight_upper : ∃ C : ℝ, ∀ x σ, (fibre x).weight σ ≤ C

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
namespace Slice
variable (s : Slice Ω ι)

def Z := ∫ x, (s.fibre x).mass ∂ν
def ρ (x : Ω) := (s.fibre x).mass/s.Z ν
def H := -(∫ x, s.ρ ν x * log (s.ρ ν x) ∂ν)
def scoreMean := ∫ x, s.ρ ν x * (s.fibre x).score ∂ν

theorem mass_meas : Measurable (fun x => (s.fibre x).mass) :=
  Finset.measurable_sum _ (fun i _ => s.measurable i)

theorem bounded : ∃ C : ℝ, ∀ x, (s.fibre x).mass ≤ C := by
  obtain ⟨C,b⟩ := s.weight_upper
  exact ⟨_,fun x => sum_le_sum (s:=univ) (fun σ _ => b x σ)⟩

theorem mass_integrable : Integrable (fun x => (s.fibre x).mass) ν := by
  obtain ⟨C,b⟩ := s.bounded
  exact Integrable.of_bound s.mass_meas.aestronglyMeasurable C (ae_of_all _ fun x =>
    by rw [Real.norm_eq_abs,abs_of_nonneg (s.fibre x).mass_nn]; exact b x)

omit [IsFiniteMeasure ν] in
theorem Z_nonneg : 0 ≤ s.Z ν := integral_nonneg fun _ => BitFibre.mass_nn _
omit [IsFiniteMeasure ν] in
theorem ρ_meas : Measurable (s.ρ ν) := s.mass_meas.div_const _
omit [IsFiniteMeasure ν] in
theorem ρ_nn (x : Ω) : 0 ≤ s.ρ ν x := div_nonneg (s.fibre x).mass_nn (s.Z_nonneg ν)
theorem ρ_int : Integrable (s.ρ ν) ν := (s.mass_integrable ν).div_const _

omit [IsFiniteMeasure ν] in
theorem ρ_one (h : 0 < s.Z ν) : ∫ x, s.ρ ν x ∂ν = 1 := by
  unfold ρ
  rw [integral_div]
  exact div_self h.ne'

theorem H_finite : Integrable (fun x => s.ρ ν x * log (s.ρ ν x)) ν := by
  obtain ⟨C,b⟩ := s.bounded
  obtain ⟨K,k⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=C/s.Z ν)).exists_bound_of_continuousOn
      Real.continuous_mul_log.continuousOn
  exact Integrable.of_bound
    (Real.continuous_mul_log.measurable.comp (s.ρ_meas ν)).aestronglyMeasurable K
    (ae_of_all _ fun x => k _ ⟨s.ρ_nn ν x,
      div_le_div_of_nonneg_right (b x) (s.Z_nonneg ν)⟩)

omit [IsFiniteMeasure ν] in
theorem log_split (h : 0 < s.Z ν) (x : Ω) :
    s.ρ ν x * log (s.fibre x).mass =
      s.ρ ν x * log (s.ρ ν x) + s.ρ ν x * log (s.Z ν) := by
  rcases (s.fibre x).mass_nn.eq_or_lt with e | p
  · simp [ρ,←e]
  rw [ρ,log_div p.ne' h.ne']
  ring

theorem log_finite (h : 0 < s.Z ν) :
    Integrable (fun x => s.ρ ν x * log (s.fibre x).mass) ν := by
  simp_rw [s.log_split ν h]
  exact (s.H_finite ν).add ((s.ρ_int ν).mul_const _)

theorem log_identity (h : 0 < s.Z ν) :
    log (s.Z ν) = s.H ν + ∫ x, s.ρ ν x * log (s.fibre x).mass ∂ν := by
  simp_rw [s.log_split ν h]
  rw [integral_add (s.H_finite ν) ((s.ρ_int ν).mul_const _),
    integral_mul_const,s.ρ_one ν h,H]
  ring

/-- Marginalizing the assignment and the free coordinates together.
The integrability of the score against ρ follows from the bound on
the *actual* log weight. No lower bound on the mask is needed. -/
theorem log_bound (h : 0 < s.Z ν) {B : ℝ}
    (cost : ∀ᵐ x ∂ν, 0 < (s.fibre x).mass →
       ∑ σ, (s.fibre x).law σ *
         ((s.fibre x).correction σ - (s.fibre x).charge σ) ≤ B) :
    Integrable (fun x => s.ρ ν x * (s.fibre x).score) ν ∧
    log (s.Z ν) ≤ s.H ν + s.scoreMean ν + B := by
  let f := fun x => s.ρ ν x * log (s.fibre x).mass
  let g := fun x => s.ρ ν x * (s.fibre x).score
  let v := fun x => f x - s.ρ ν x * B
  have iv : Integrable v ν := (s.log_finite ν h).sub ((s.ρ_int ν).mul_const B)
  have low : v ≤ᵐ[ν] g := by
    filter_upwards [cost] with x hx
    unfold v f g
    rcases (s.fibre x).mass_nn.eq_or_lt with z | a
    · simp [ρ,←z]
    apply sub_le_iff_le_add.mpr
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (((s.fibre x).log_le a).trans
      (add_le_add_right (hx a) _)) (s.ρ_nn ν _)
  have ig : Integrable g ν := by
    obtain ⟨C,b⟩ := s.score_upper
    apply (iv.norm.add ((s.ρ_int ν).mul_const C).norm).mono'
      ((s.ρ_meas ν).mul s.score_meas).aestronglyMeasurable
    filter_upwards [low] with x hx
    have hx' := mul_le_mul_of_nonneg_left (b x) (s.ρ_nn ν x)
    change ‖g x‖ ≤ ‖v x‖ + ‖s.ρ ν x*C‖
    change v x ≤ g x at hx
    simp only [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [neg_le_abs (v x),abs_nonneg (s.ρ ν x*C)],
      by unfold g; linarith [le_abs_self (s.ρ ν x*C),abs_nonneg (v x)]⟩
  have le := integral_mono_ae iv ig low
  unfold v at le
  rw [integral_sub (s.log_finite ν h) ((s.ρ_int ν).mul_const B),
    integral_mul_const,s.ρ_one ν h,one_mul] at le
  refine ⟨ig,?_⟩
  rw [s.log_identity ν h,scoreMean]
  unfold g at le
  linarith

end Slice
end SunHu.Defect
