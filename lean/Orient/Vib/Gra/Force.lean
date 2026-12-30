import Orient.Vib.Gra.Center

/-! The two force variance estimates in (B), in factored form. For a list
use the weighted maximum of test differences as `test`; for a wall use
the square root of the wall Hessian in the test direction. The latter
depends on the field at which the derivative is taken.
Directions used to take a trace need not be orthogonal in the Euclidean
metric. -/
noncomputable section
open MeasureTheory Finset Orient.Couple
namespace Orient.Vib

variable {d : ℕ} {K : Vec d → ℝ} {P : Measure (Vec d)}

def varianceCost (P : Measure (Vec d)) (f : Vec d → ℝ) :=
  ∫ x, (f x - ∫ y, f y ∂P)^2 ∂P

structure ForceTest (K : Vec d → ℝ) (P : Measure (Vec d)) (f : Vec d → ℝ) where
  size : ℕ
  coeff : Fin size → Vec d → ℝ
  test : Fin size → Vec d → Vec d → ℝ
  smooth : ContDiff ℝ 1 f
  square : MemLp f 2 P
  moment : ∀ i, Integrable (fun x => coeff i x ^ 2) P
  deriv : ∀ x v, |fderiv ℝ f x v| ≤ ∑ i, coeff i x * test i x v
  dual : ∀ x v, ∑ i, test i x v ^ 2 ≤ fderiv ℝ (fderiv ℝ K) x v v

namespace ForceTest
variable {f : Vec d → ℝ} (a : ForceTest K P f)

def expense := ∑ i, ∫ x, a.coeff i x ^ 2 ∂P

lemma derivative (x v : Vec d) :
    (fderiv ℝ f x v)^2 ≤ (∑ i, a.coeff i x ^ 2) * fderiv ℝ (fderiv ℝ K) x v v := by
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (a.deriv x v) 2).trans
    ((sum_mul_sq_le_sq_mul_sq univ (fun i => a.coeff i x) (fun i => a.test i x v)).trans
      (mul_le_mul_of_nonneg_left (a.dual x v) (sum_nonneg fun _ _ => sq_nonneg _)))

theorem variance (bl : BrascampLieb) (hk : SmoothEnergy K) (hp : Boltzmann K P) :
    varianceCost P f ≤ a.expense := by
  have h := bl d K hk P hp f a.smooth a.square (fun x => ∑ i, a.coeff i x ^ 2)
    (integrable_finsetSum _ fun i _ => a.moment i) a.derivative
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
  rw [integral_finsetSum _ (fun i _ => a.moment i)] at h
  exact h

include a in
lemma centered_sq [IsProbabilityMeasure P] :
    Integrable (fun x => (f x - ∫ y, f y ∂P)^2) P :=
  (a.square.sub (memLp_const _)).integrable_sq

end ForceTest

structure ForceFamily (K : Vec d → ℝ) (P : Measure (Vec d)) where
  n : ℕ
  direction : Fin n → Vec d →L[ℝ] ℝ
  component : Fin n → Vec d → ℝ
  tests : ∀ i, ForceTest K P (component i)

namespace ForceFamily
variable (g : ForceFamily K P)

def penalty (u : Vec d) := ∑ i, g.direction i u ^ 2
def eval (x u : Vec d) := ∑ i, g.component i x * g.direction i u
def mean : Vec d →L[ℝ] ℝ := ∑ i, (∫ x, g.component i x ∂P) • g.direction i
def scatter (x : Vec d) := ∑ i, (g.component i x - ∫ y, g.component i y ∂P)^2
def expense := ∑ i, (g.tests i).expense

lemma young (x u : Vec d) :
    g.eval x u - g.penalty u/2 ≤ g.mean u + g.scatter x/2 := by
  rw [eval,penalty,scatter,mean,_root_.sum_apply,Finset.sum_div,Finset.sum_div,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [smul_apply,smul_eq_mul]
  linarith only [sq_nonneg (g.component i x - (∫ y, g.component i y ∂P) - g.direction i u)]

lemma integrable [IsProbabilityMeasure P] : Integrable g.scatter P :=
  integrable_finsetSum _ fun i _ => (g.tests i).centered_sq

theorem trace_variance (bl : BrascampLieb) (hk : SmoothEnergy K) (hp : Boltzmann K P) :
    (∫ x, g.scatter x ∂P) ≤ g.expense := by
  have := hp.1
  unfold scatter
  rw [integral_finsetSum _ (fun i _ => (g.tests i).centered_sq)]
  exact sum_le_sum fun i _ => (g.tests i).variance bl hk hp

end ForceFamily
end Orient.Vib
