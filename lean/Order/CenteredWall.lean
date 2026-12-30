import Order.WallChart

noncomputable section
open LJ Real Finset MeasureTheory
open scoped RealInnerProductSpace
namespace Orient.Vib.Pinned
open FinVol

variable {d : ℕ} {F : Vec d → ℝ}

theorem centered_hessian (p : MassPath F) {t : ℝ} (ht : 0 < t)
    (h : ContDiff ℝ 2 F) (x v : Vec d) :
    Mod.D₂ (p.energy t) x v v = Mod.D₂ F x v v + 2*t*‖v‖^2 := by
  have same : Mod.D₂ (p.energy t) x = Mod.D₂ (massive F t) x := by
    rw [show p.energy t = tiltedEnergy (massive F t) (innerSL ℝ (p.tilt t)) 1 by
      funext z
      rw [MassPath.energy,shifted,tiltedEnergy,one_mul,innerSL_apply_apply]]
    exact tilt_hess (p.smooth t ht) _ _ x
  have mass : ContDiff ℝ 2 (fun z : Vec d => t*‖z‖^2) :=
    contDiff_const.mul (contDiff_id.norm_sq ℝ)
  rw [same]
  unfold massive
  rw [Mod.hess_add h mass,(Mod.Line.along (mass.contDiffAt (x := x)) v).second.unique
    ((Mod.square_line x v).scale t).second]
  ring

theorem centered_mean_zero (p : MassPath F) {t : ℝ} (ht : 0 < t) (v : Vec d) :
    (∫ z, ⟪v,z⟫ ∂probability (p.energy t)) = 0 := by
  have hk := p.regular ht
  have hp := probability_gibbs hk
  have := hp.1
  have hi : Integrable (fun z => z) (probability (p.energy t)) :=
    (gibbs_second hk hp).integrable (by norm_num)
  have mean : (∫ z, z ∂probability (p.energy t)) = 0 := p.center t ht
  change (∫ z, (innerSL ℝ v) z ∂probability (p.energy t)) = 0
  rw [(innerSL ℝ v).integral_comp_comm hi,mean,map_zero]

end Orient.Vib.Pinned
