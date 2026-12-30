import Orient.Vib.Integrate

/-! Removing wall regularization at fixed volume. The same approximation
works for the partition function and for the numerator of the trace.
No uniformity in the dimension or in t is needed in this step. -/
noncomputable section
open Filter Topology MeasureTheory
namespace Orient.Vib.FinVol

variable {M : ℕ} {w : Field M → ℝ} {t : ℝ}

structure Approximation (w : Field M → ℝ) where
  fn : ℕ → Field M → ℝ
  ok : ∀ i, Weight (fn i)
  limit : ∀ᵐ u, Tendsto (fun i => fn i u) atTop (𝓝 (w u))

namespace Approximation

variable (p : Approximation w)

lemma converge (ht : 0 < t) :
    Tendsto (fun i => partition (p.fn i) t) atTop (𝓝 (partition w t)) := by
  refine tendsto_integral_of_dominated_convergence _ (fun i =>
    ((p.ok i).measurable t).aestronglyMeasurable)
    (gauss_field ht M) (fun i => .of_forall ((p.ok i).upper t)) ?_
  exact p.limit.mono fun u hu => hu.mul_const _

lemma log_limit (h : Weight w) (ht : 0 < t) :
    Tendsto (fun i => freeLog (p.fn i) t) atTop (𝓝 (freeLog w t)) :=
  ((p.converge ht).log (h.pos ht).ne').div_const _

lemma trace_limit (h : Weight w) (ht : 0 < t) :
    Tendsto (fun i => trace (p.fn i) t) atTop (𝓝 (trace w t)) := by
  refine Tendsto.div_const (Tendsto.div ?_ (p.converge ht) (h.pos ht).ne') _
  have hp : 0 < t/2 := half_pos ht
  refine tendsto_integral_of_dominated_convergence _
    (F := fun i u => squares u * weighted (p.fn i) t u)
    (fun i => ((show Measurable (squares (M := M)) by unfold squares; fun_prop).mul
      ((p.ok i).measurable t)).aestronglyMeasurable)
    ((gauss_field hp M).const_mul (t/2)⁻¹) ?_
    (p.limit.mono fun u hu => (hu.mul_const _).const_mul _)
  intro i
  refine .of_forall fun u => ?_
  have s : 0 ≤ squares u := by unfold squares; positivity
  rw [norm_mul,Real.norm_of_nonneg s,le_inv_mul_iff₀ hp,← mul_assoc]
  refine (mul_le_mul (show t/2*squares u ≤ Real.exp (t/2*squares u) by
    linarith [Real.add_one_le_exp (t/2*squares u)])
    ((p.ok i).upper t u) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  unfold squares
  exact le_of_eq (by ring)

end Approximation

theorem tracePair_limit {L : ℕ} {v : Field L → ℝ} {B : ℝ}
    (hm : 0 < M) (hl : 0 < L) (hv : Weight v) (hw : Weight w)
    (p : Approximation v) (q : Approximation w)
    (bound : ∀ᶠ i in atTop, TracePair (p.fn i) (q.fn i) B) :
    TracePair v w B := by
  have x : 0 < startMass M := by unfold startMass; positivity
  have y : 0 < startMass L := by unfold startMass; positivity
  constructor
  · intro t ht
    exact le_of_tendsto (p.trace_limit hv (y.trans_le ht.1)) (bound.mono fun _ i => i.1 t ht)
  intro t ht
  have e := x.trans_le ht
  exact le_of_tendsto ((p.trace_limit hv e).sub (q.trace_limit hw e)).abs
    (bound.mono fun _ i => i.2 t ht)

end Orient.Vib.FinVol
