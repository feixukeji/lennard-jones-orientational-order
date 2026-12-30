import Order.IdealRepresentation
import Order.WallTypical

noncomputable section
open LJ Real MeasureTheory Finset
open scoped Classical
namespace Orient.Swap.Str
open Concrete

theorem ideal_walls {a : Params} {U : Correction} {l c C s J : ℝ} {M k R d : ℕ}
    {T : Field M ≃L[ℝ] Vec d} {G : Gibbs d} (p : Vib.Mod.Valid a U l c C M)
    (metric : ∀ u, ‖T u‖^2 = idealMetric R u)
    (supp : G.support = modelSupport a k T) (energy : G.K = modelEnergy a U k l R s J T)
    (center : (∫ x, T.symm x ∂G.P) = 0) (size : 8*2^k ≤ M)
    (small : 32/(a.b^2*a.β)/(curvature c/4)*2*series 1 ≤ 1/512) :
    Walls G (univ : Finset (Vib.Mod.Idx M k)) (fun i x => wallCoord a T i x) (singleRate a c) := by
  have hb := p.base
  have hβ := p.margin.beta
  have hc := p.forms.lo
  have strong := model_strong p metric supp energy
  have clear (x) (hx : x ∈ G.support) : clearField a k (T.symm x) := by
    rw [supp] at hx
    exact hx
  have eval (i : Vib.Mod.Idx M k) (x) :
      wallCoord a T i x = Vib.Mod.argument a i (T.symm x) := rfl
  refine ⟨?_,?_,?_⟩
  · intro i _
    refine ⟨(wallCoord a T i).continuous.measurable.norm,fun x hx => clear x hx i,?_,?_⟩
    · intro x y
      rw [interpolate,show (1:ℝ)-1/2 = 1/2 by norm_num,map_add,map_smul,map_smul]
    intro x hx y hy
    refine ⟨(strong x hx y hy).1,?_⟩
    have mid := remove_midpoint p (clear x hx) (clear y hy) R i size
    dsimp only [wallCost] at mid
    simp only [energy,modelEnergy,eval,pull_half]
    linarith only [mid]
  · intro i _
    unfold singleRate
    positivity
  intro i _
  have int : Integrable T.symm G.P :=
    T.symm.toContinuousLinearMap.integrable_comp (G.lp.integrable one_le_two)
  have mean : (∫ x, wallCoord a T i x ∂G.P) = 0 := by
    change (∫ x, Vib.Mod.argument a i (T.symm x) ∂G.P) = 0
    rw [(Vib.Mod.argument a i).integral_comp_comm int,center,map_zero]
  have pos := curvature_pos hc
  refine typical_linear (v := 32/(a.b^2*a.β)) (by positivity) strong (wallCoord a T i)
    mean (by positivity) ?_ small
  intro x
  have bound : 8*2^i.2.1.val ≤ M :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_lt_succ i.2.1.isLt))).trans size
  have edge : Vib.Mod.edges (T.symm x) ≤ ‖x‖^2 := by
    rw [← pull_metric metric,idealMetric]
    linarith only [Vib.Mod.edges_nn (T.symm x),sq_nonneg ‖Vib.mean (pinSet R M) (T.symm x)‖]
  refine (Vib.Mod.wall_dual hb hβ bound (T.symm x) i.1 i.2.2).trans
    (mul_le_mul ?_ edge (Vib.Mod.edges_nn _) (by positivity))
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))

end Orient.Swap.Str
