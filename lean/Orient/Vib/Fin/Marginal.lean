import Orient.Vib.Fin.Halving
import Mathlib.Analysis.Convex.Approximation

/-! The wall moment estimate on its range. An affine minorant at the
origin suffices for the comparison with the mode. The constants need
only be uniform for range dimensions at most four. -/
noncomputable section
open MeasureTheory Real Set
namespace Orient.Vib.FinVol

variable {k : ℕ} {V : Vec k → ℝ}

def prob (V : Vec k → ℝ) (x : Vec k) := exp (-V x)

structure Marginal (V : Vec k → ℝ) : Prop where
  convex : ConvexOn ℝ univ V
  mass : ∫ x, prob V x = 1
  centered : ∀ l : Vec k →L[ℝ] ℝ,
    Integrable (fun x => l x*prob V x) ∧ (∫ x, l x*prob V x) = 0

def dimensionCost (k : ℕ) : ℝ := 2*2^k

lemma halve (f : Vec k → ℝ) :
    (∫ x, f ((2:ℝ)⁻¹ • x)) = 2^k * ∫ x, f x := by
  simpa using Measure.integral_comp_inv_smul_of_nonneg volume f (by norm_num : (0:ℝ) ≤ 2)

namespace Marginal
variable (p : Marginal V)
include p

lemma integrable : Integrable (prob V) :=
  Integrable.of_integral_ne_zero (p.mass.trans_ne one_ne_zero)

lemma midpoint (x : Vec k) :
    (∫ y, prob V ((2:ℝ)⁻¹ • (x+y))) = 2^k := by
  rw [integral_add_left_eq_self (f := fun y => prob V ((2:ℝ)⁻¹ • y)) x,
    halve,p.mass,mul_one]

lemma mode (x : Vec k) : V 0 ≤ V x + dimensionCost k := by
  obtain ⟨l,c,h,e⟩ := ConvexOn.exists_affine_le_of_lt (𝕜 := ℝ) (mem_univ (0:Vec k))
    (show V 0-1 < V 0 by linarith) isClosed_univ
    (p.convex.continuousOn isOpen_univ).lowerSemicontinuousOn p.convex
  have eq : l 0 + c = V 0-1 := e
  rw [map_zero,zero_add] at eq
  let A := c-V x+2
  have d (y : Vec k) : A*prob V y + l y*prob V y ≤ 2*prob V ((2:ℝ)⁻¹ • (x+y)) := by
    have a : l y+c ≤ V y := h ⟨y,mem_univ _⟩
    have b := p.convex.2 (mem_univ x) (mem_univ y) (by norm_num : 0 ≤ (2:ℝ)⁻¹)
      (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)
    rw [← smul_add,smul_eq_mul,smul_eq_mul] at b
    let z := (2:ℝ)⁻¹ • (x+y)
    have e' : A + l y ≤ 2*exp (V y - V z) := by
      unfold A z
      linarith [Real.add_one_le_exp (V y - V ((2:ℝ)⁻¹ • (x+y)))]
    rw [← add_mul]
    refine (mul_le_mul_of_nonneg_right e' (exp_pos _).le).trans_eq ?_
    rw [prob,mul_assoc,← Real.exp_add,show V y-V z + -V y = -V z by ring]
  have hi : Integrable (fun y => prob V ((2:ℝ)⁻¹ • (x+y))) :=
    Integrable.of_integral_ne_zero ((p.midpoint x).trans_ne (by positivity))
  have a := p.integrable.const_mul A
  have b := p.centered l
  have t := integral_mono (a.add b.1) (hi.const_mul 2) d
  simp only [Pi.add_apply] at t
  rw [integral_add a b.1,integral_const_mul,integral_const_mul,p.midpoint,p.mass,b.2] at t
  unfold A at t
  unfold dimensionCost
  linarith

lemma ratio {ψ : Vec k → ℝ} (without : ConvexOn ℝ univ (V-ψ)) (zero : ψ 0 = 0)
    (gap : ∀ x, 4*ψ ((2:ℝ)⁻¹ • x) ≤ ψ x) (x : Vec k) :
    exp (ψ x/2) * prob V x ≤ exp (dimensionCost k)*prob V ((2:ℝ)⁻¹ • x) := by
  have a := without.2 (mem_univ x) (mem_univ 0) (by norm_num : 0 ≤ (2:ℝ)⁻¹)
    (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)
  simp only [smul_zero,add_zero,Pi.sub_apply,smul_eq_mul,zero] at a
  rw [prob,prob,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith [p.mode ((2:ℝ)⁻¹ • x),gap x]

theorem wall_moment {c : ℝ} (h : 3/4 < c) (e : c < 1)
    (without : ConvexOn ℝ univ (V - fun x => Radial.cut c ‖x‖)) (r : ℝ) :
    IntegrableOn (fun x => exp (Radial.cut c ‖x‖/2)*prob V x) {x | r ≤ ‖x‖} ∧
    (∫ x in {x | r ≤ ‖x‖}, exp (Radial.cut c ‖x‖/2)*prob V x) ≤
      exp (dimensionCost k)*2^k * ∫ x in {x | r/2 ≤ ‖x‖}, prob V x := by
  let D := {x : Vec k | r ≤ ‖x‖}
  let E := {x : Vec k | r/2 ≤ ‖x‖}
  have md : MeasurableSet D := measurableSet_le measurable_const continuous_norm.measurable
  have me : MeasurableSet E := measurableSet_le measurable_const continuous_norm.measurable
  let G := fun x => exp (dimensionCost k) * E.indicator (prob V) ((2:ℝ)⁻¹ • x)
  have ig : Integrable G := ((p.integrable.indicator me).comp_smul
    (by norm_num : (2:ℝ)⁻¹ ≠ 0)).const_mul _
  let f := fun x => exp (Radial.cut c ‖x‖/2)*prob V x
  have b (x) : D.indicator f x ≤ G x := by
    by_cases hx : x ∈ D
    · have hy : (2:ℝ)⁻¹ • x ∈ E := by
        rw [mem_ofPred,norm_smul,Real.norm_of_nonneg (by norm_num)]
        linarith [show r ≤ ‖x‖ from hx]
      unfold G
      rw [indicator_of_mem hx,indicator_of_mem hy]
      refine p.ratio without ?_ (fun y => ?_) x
      · rw [norm_zero,Radial.cut,ite_eq_left (by linarith),Radial.flat (by norm_num)]
      rw [norm_smul,Real.norm_of_nonneg (by norm_num),← div_eq_inv_mul]
      exact Radial.half_bound h e _
    rw [indicator_of_notMem hx]
    exact mul_nonneg (exp_pos _).le (indicator_nonneg (fun _ _ => (exp_pos _).le) _)
  have cv := continuousOn_univ.mp (p.convex.continuousOn isOpen_univ)
  have m : Continuous f := (((Radial.smooth e).continuous.comp continuous_norm).div_const
    (2:ℝ)).rexp.mul cv.neg.rexp
  have i := ig.mono_nonneg (m.measurable.indicator md).aestronglyMeasurable
    (.of_forall fun x => indicator_nonneg (fun _ _ => mul_nonneg (exp_pos _).le (exp_pos _).le) x)
    (.of_forall b)
  have q := integral_mono i ig b
  unfold G at q
  rw [integral_indicator md,integral_const_mul,halve,integral_indicator me,← mul_assoc] at q
  exact ⟨(integrable_indicator_iff md).mp i,q⟩

end Marginal
end Orient.Vib.FinVol
