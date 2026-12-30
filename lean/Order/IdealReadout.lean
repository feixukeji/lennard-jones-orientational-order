import Order.IdealRepresentation

noncomputable section
open LJ Real MeasureTheory
open scoped Classical
namespace Orient.Swap.Str
open Concrete

theorem ideal_readout {a : Params} {c : ℝ} {j d : ℕ} {G : Gibbs d}
    (hm : 0 < a.M j) (T : Field (a.M j) ≃L[ℝ] Vec d)
    (metric : ∀ u, ‖T u‖^2 = idealMetric (a.R j) u)
    (center : (∫ x, T.symm x ∂G.P) = 0) (strong : G.Strong c) :
    ∃ Y : Ideal a j G c, ∀ x, Y.read x = fullRead hm (T.symm x) := by
  let site (v : Lattice) : Field (a.M j) →L[ℝ] Plane :=
    ContinuousLinearMap.proj (Vib.FinVol.translation hm v (rootSite hm))
  let coord (v : Lattice) (i : Fin 2) : Field (a.M j) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp (site v)
  have eval (u : Field (a.M j)) (v : Lattice) : fullRead hm u v = site v u :=
    Vib.FinVol.reindex hm u (rootSite hm) v
  have int : Integrable T.symm G.P :=
    T.symm.toContinuousLinearMap.integrable_comp (G.lp.integrable one_le_two)
  refine ⟨⟨fun x => fullRead hm (T.symm x),?_,?_,?_,?_,strong⟩,fun _ => rfl⟩
  · apply Measurable.of_eval
    intro v
    simp only [eval]
    exact (site v).continuous.measurable.comp T.symm.continuous.measurable
  · intro v i
    simp only [eval]
    exact (coord v i).integrable_comp int
  · intro v i
    simp only [eval]
    change (∫ x, coord v i (T.symm x) ∂G.P) = 0
    rw [(coord v i).integral_comp_comm int,center,map_zero]
  intro x y
  have sub : fullRead hm (T.symm x) - fullRead hm (T.symm y) =
      fullRead hm (T.symm (x-y)) := by
    funext v
    simp only [Pi.sub_apply,eval,map_sub]
  rw [sub,control,← pull_metric metric (x-y),idealMetric]
  refine add_le_add ?_ (read_gradient (R := a.R j) hm (T.symm (x-y)))
  exact le_of_eq (congrArg (fun v : Plane => ‖v‖^2) (read_pin (R := a.R j) hm (T.symm (x-y))))

end Orient.Swap.Str
