import Orient.Vib.Entropy
import Orient.Vib.Cpl.Moments

/-! Response estimates without differentiating a parameterized Gibbs
integral. Compare two ensembles by the entropy tangent inequality. The
work term cancels the linear part of a deterministic field comparison.
All expectations are unnormalized by the number of sites in this file. -/
noncomputable section
open MeasureTheory Filter Topology Orient.Couple Orient.Vib.Cpl
open scoped ENNReal
namespace Orient.Vib.FinVol

structure Ensemble (d : ℕ) where
  K : Vec d → ℝ
  smooth : SmoothEnergy K
  Z : ℝ
  pos : 0 < Z
  P : Measure (Vec d)
  prob : IsProbabilityMeasure P
  law_eq : P = volume.withDensity (fun x => ENNReal.ofReal (law K Z x))
  score : Vec d → ℝ
  int : Integrable score P

namespace Ensemble
variable {d : ℕ} (a b : Ensemble d)

attribute [local instance] prob

def value := Real.log a.Z
def slope := ∫ x, a.score x ∂a.P

lemma entropy : HasEntropy a.P ((∫ u, a.K u ∂a.P) + a.value) :=
  gibbs_entropy a.smooth a.pos a.law_eq

lemma integrable : Integrable b.K a.P := integrable_energy b.smooth a.entropy.2.1

lemma compare :
    a.value - b.value ≤ ∫ u, b.K u - a.K u ∂a.P := by
  rw [integral_sub (a.integrable b) (a.integrable a)]
  have e := variational b.smooth b.pos b.law_eq a.entropy
  unfold value at *
  linarith

/-- A same-field, one-sided Taylor remainder. For a correction change
take `s=0`. For a spacing change use `s = new spacing - old spacing`. -/
def Remainder (s B : ℝ) :=
  ∃ g, Budget a.P g B ∧ ∀ u, b.K u - a.K u + s*a.score u ≤ g u

lemma lower {s B : ℝ} (h : a.Remainder b s B) :
    a.value + s*a.slope - B ≤ b.value := by
  obtain ⟨g,p,e⟩ := h
  have i : Integrable (fun u => b.K u - a.K u) a.P := (a.integrable b).sub (a.integrable a)
  have q := (p.major (i.add (a.int.const_mul s)) e).2
  simp only [Pi.add_apply] at q
  rw [integral_add i (a.int.const_mul s),integral_const_mul] at q
  unfold slope
  linarith [a.compare b]

/-- `t` can be any positive upper bound on the parameter increment.
The last inequality follows by Young's inequality from the lower Hessian
bound in the field, a dual estimate on the force change, and a bound on
the mixed field/spacing derivative. The two error densities may depend
on the individual fields, never on the choice of transport. -/
def Transfer (δ B : ℝ) :=
  ∀ t, δ < t → ∃ g h, Budget a.P g B ∧ Budget b.P h B ∧ ∀ u v,
    t * |a.score u - b.score v| + b.K u + fderiv ℝ a.K u (v-u) ≤
      b.K v + t^2*(g u + h v)

private lemma integrate_transfer {J : Plan d d} {g h : Vec d → ℝ} {t B : ℝ}
    (ht : 0 < t) (hj : Coupled a.P b.P J) (hg : Budget a.P g B) (hh : Budget b.P h B)
    (w : ∀ u v, t * |a.score u - b.score v| + b.K u + fderiv ℝ a.K u (v-u) ≤
      b.K v + t^2*(g u + h v)) :
    t * |a.slope-b.slope| + (∫ u, b.K u ∂a.P) + (∫ z, work a.K z ∂J) ≤
      (∫ v, b.K v ∂b.P) + t^2*(B+B) := by
  have l : Integrable (fun z : Sample d d => a.score z.1) J :=
    (fst_mp hj).integrable_comp_of_integrable a.int
  have r : Integrable (fun z : Sample d d => b.score z.2) J :=
    (snd_mp hj).integrable_comp_of_integrable b.int
  have x : Integrable (fun z : Sample d d => b.K z.1) J :=
    (fst_mp hj).integrable_comp_of_integrable (a.integrable b)
  have y : Integrable (fun z : Sample d d => b.K z.2) J :=
    (snd_mp hj).integrable_comp_of_integrable (b.integrable b)
  have m := work_integrable a.smooth a.entropy.2.1 b.entropy.2.1 hj
  have z : Integrable (fun z : Sample d d => |a.score z.1 - b.score z.2|) J := (l.sub r).abs
  have s := Budget.marginals hj hg hh
  have q := ((Budget.add (show Budget J (fun z => b.K z.2) (∫ z, b.K z.2 ∂J) from
    ⟨y,le_rfl⟩) (s.mul (sq_nonneg t))).major (((z.const_mul t).add x).add m)
      (fun p => w p.1 p.2)).2
  have f : Integrable (fun z : Sample d d => t*|a.score z.1 - b.score z.2| + b.K z.1) J :=
    (z.const_mul t).add x
  simp only [Pi.add_apply] at q
  rw [integral_add f m,integral_add (z.const_mul _) x,integral_const_mul,
    first_marginal hj _ (a.integrable b),second_marginal hj _ (b.integrable b)] at q
  have v := abs_integral_le_integral_abs (μ := J) (f := fun z => a.score z.1-b.score z.2)
  rw [integral_sub l r,first_marginal hj _ a.int,second_marginal hj _ b.int] at v
  unfold slope
  exact le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v ht.le) le_rfl) le_rfl) q

theorem transfer (tr : MidpointTransport) {δ B : ℝ} (hd : 0 ≤ δ) (h : a.Transfer b δ B) :
    |a.slope-b.slope| ≤ 2*B*δ := by
  obtain ⟨J,hj,_,e⟩ := entropy_gradient tr a.smooth a.pos a.law_eq b.entropy
  have p := variational b.smooth b.pos b.law_eq a.entropy
  have lim : Tendsto (fun t : ℝ => 2*B*t) (𝓝[>] δ) (𝓝 (2*B*δ)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have pos := hd.trans_lt (show δ < t from ht)
  obtain ⟨g,f,hg,hf,w⟩ := h t ht
  have i := a.integrate_transfer b pos hj hg hf w
  apply le_of_mul_le_mul_left _ pos
  unfold value at p e
  linarith

end Ensemble
end Orient.Vib.FinVol
