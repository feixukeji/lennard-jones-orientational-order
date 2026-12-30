import Order.SpacingCost
import Order.PartialSlope

noncomputable section
open LJ Real MeasureTheory
namespace Orient.Vib.Mod
open Concrete FinVol Cpl

theorem score_budget {a : Params} {M : ℕ} {x c C A : ℝ} {U : Correction}
    (p : Valid a U x c C M) (hm : 0 < M) (k n : ℕ) (ha : 0 ≤ A)
    (sm : ∀ u, ContDiffAt ℝ 2 (costAt a U M) (x,u))
    (bound : ∀ u, |fderiv ℝ (costAt a U M) (x,u) (1,0)| ≤ A*massScale u) :
    let P := model a M U k n x
    (∀ z, P.score z = -fderiv ℝ (costAt a U M) (x,(pack M).symm z) (1,0)) ∧
      |P.slope| ≤ A*(1+6/c)*sites M := by
  intro P
  have formula (z : Vec (dim M)) :
      score a U M x z = -fderiv ℝ (costAt a U M) (x, (pack M).symm z) (1,0) := by
    let u := (pack M).symm z
    have eq : (fun y => offset a U M y - smoothEnergy a U y u) =
        -(fun y => costAt a U M (y,u)) := by
      funext y
      exact (neg_sub _ _).symm
    rw [score, eq, deriv.neg, (partial_derivatives _ u (sm u)).2.1]
  have cont : Continuous (score a U M x) := by
    rw [funext formula]
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have ev : ContinuousAt (fun y => fderiv ℝ (costAt a U M) y (1,0)) (x, (pack M).symm z) :=
      ((sm _).fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply continuousAt_const
    have path : ContinuousAt (fun y : Vec (dim M) => (x, (pack M).symm y)) z := by fun_prop
    exact (ev.comp (f := fun y => (x, (pack M).symm y)) path).neg
  have le (z : Vec (dim M)) : |score a U M x z| ≤ A * (sites M + edges ((pack M).symm z)) := by
    rw [formula, abs_neg]
    exact bound _
  have budget := (p.model_budget hm k n).mul ha
  have int : Integrable (score a U M x) P.P :=
    budget.1.mono' cont.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact le z)
  have actual : P.score = score a U M x := by
    refine (p.model_eq hm k n).2.2.trans ?_
    unfold slopeField
    apply ite_eq_left
    rw [← (p.model_eq hm k n).1.2]
    exact int
  refine ⟨fun z => by rw [actual, formula], ?_⟩
  rw [Ensemble.slope, actual, mul_assoc A]
  exact abs_integral_le_integral_abs.trans (budget.major int.abs le).2

end Orient.Vib.Mod
