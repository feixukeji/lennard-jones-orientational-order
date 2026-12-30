import Order.ChangeHessian
import Order.DirectionalEnergy
import Order.CorrectionTail

/-! For two corrections, both the change in the smooth energy and the
change in force are controlled by the plane norm of their difference. -/
noncomputable section
open LJ Filter
namespace Orient.Vib.Mod
open Concrete

theorem change_field (w : Window) :
    ∀ᶠ a in table w, 0 ≤ a.geometryBound ∧ ∀ U W L H,
      Regular a.η L U → Regular a.η H W → ∀ δ, 0 ≤ δ → PlaneNorm a.η (U-W) δ →
      ∀ x ∈ FinVol.interval a.w, ∀ {M : ℕ} (u v : Field M),
        let F := fun y : Field M => smoothEnergy a U x y-smoothEnergy a W x y
        |F u| ≤ a.geometryBound*δ*edges u ∧
        |fderiv ℝ F u v| ≤ a.geometryBound*δ*(edges u+edges v) := by
  filter_upwards [difference_lists w,FinVol.domains w] with a budget dom
  have hr := budget.1
  have t : 0 ≤ pathCost (listRadius a) := by unfold pathCost; positivity
  have hg : 0 ≤ a.geometryBound := le_trans (by positivity) budget.2.1
  refine ⟨hg,?_⟩
  intro U W L H h g δ hd hn x hx M u v F
  have m := dom.margin x hx
  have r := regular_sub h g
  have b := budget.2.2 _ _ r _ hd hn x hx M
  have s := (smooth_energy m h M).of_le (m := 2) (by norm_num)
  have t' := (smooth_energy m g M).of_le (m := 2) (by norm_num)
  have z : F 0 = 0 := by unfold F; rw [energy_origin m,energy_origin m,sub_self]
  have zero : fderiv ℝ F 0 = 0 := by
    unfold F
    rw [fderiv_fun_sub (s.differentiable (by norm_num) _) (t'.differentiable (by norm_num) _),
      stationary_origin m h,stationary_origin m g,sub_zero]
  have bound (y z : Field M) : |D₂ F y z z| ≤ a.geometryBound*δ*edges z := by
    refine (change_hessian m h g hr hd b y z).trans ?_
    have e := mul_le_mul_of_nonneg_right
      (show 5*pathCost (listRadius a) ≤ a.geometryBound by linarith [budget.2.1])
      (mul_nonneg hd (edges_nn z))
    linarith only [e]
  have d := control_energy (F := F) (s.sub t') (by positivity : 0 ≤ a.geometryBound*δ)
    z zero bound u v
  exact ⟨d.1.trans (half_le_self (mul_nonneg (by positivity) (edges_nn _))),d.2⟩

end Orient.Vib.Mod
