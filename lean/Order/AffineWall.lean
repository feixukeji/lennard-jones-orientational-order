import Orient.Vib.Mod.Walls
import Orient.Vib.Gra.Tangent

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Pinned
open FinVol

variable {d : ℕ}

theorem penalty_tangent (n : ℕ) (x y : Vec 4) :
    Mod.penalty (Radial.join n) x + fderiv ℝ (Mod.penalty (Radial.join n)) x (y-x) ≤
      Mod.penalty (Radial.join n) y := by
  have hc := Radial.join_mem n
  obtain ⟨_,h⟩ := Radial.curvature hc.2
  have lower (z v : Vec 4) : 0 * ‖v‖^2 ≤ Couple.Hess (Mod.penalty (Radial.join n)) z v := by
    rw [zero_mul]
    exact (Mod.penalty_hessian hc h z v).1.1
  simpa only [zero_div,zero_mul,add_zero,add_sub_cancel] using
    Couple.taylor_lower (Mod.penalty_smooth hc) lower x (y-x)

theorem affine_penalty (n : ℕ) (b : Vec 4) (A : Vec d →L[ℝ] Vec 4) :
    let f := fun x => Mod.penalty (Radial.join n) (b + A x)
    ContDiff ℝ 2 f ∧ ∃ M : ℝ, ∀ x v, Mod.D₂ f x v v ∈ Set.Icc 0 (M*‖v‖^2) := by
  intro f
  have hc := Radial.join_mem n
  have smooth := Mod.penalty_smooth (E := Vec 4) hc
  have sm : ContDiff ℝ 2 f := smooth.comp ((contDiff_const (c := b)).add A.contDiff)
  obtain ⟨B,h⟩ := Radial.curvature hc.2
  have hb : 0 ≤ B := (h 0).1.trans (h 0).2
  refine ⟨sm,B*‖A‖^2,fun x v => ?_⟩
  have eq : Mod.D₂ f x v v =
      Mod.D₂ (Mod.penalty (Radial.join n)) (b + A x) (A v) (A v) := by
    refine (Mod.Line.along (sm.contDiffAt (x := x)) v).second.deriv.symm.trans ?_
    simp only [f,map_add,map_smul,← add_assoc]
    exact (Mod.Line.along (smooth.contDiffAt (x := b + A x)) (A v)).second.deriv
  rw [eq]
  have bounds := (Mod.penalty_hessian hc h (b + A x) (A v)).1
  refine ⟨bounds.1,bounds.2.trans ?_⟩
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm v) 2) hb

end Orient.Vib.Pinned
