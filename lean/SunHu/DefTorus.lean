import SunHu.DefPacking
import Mathlib.Analysis.Normed.Group.Quotient

/-! Taking nearest representatives in the quotient metric. The period
subgroup need only be closed, and the argument does not choose a global
lattice chart. -/
open LJ MeasureTheory Metric
open scoped Classical
noncomputable section
namespace SunHu.Defect

theorem quotient_planar (Γ : AddSubgroup Plane) [IsClosed (Γ : Set Plane)] :
    Planar (Plane ⧸ Γ) := by
  intro x
  have a (y : Plane ⧸ Γ) :
      ∃ m : Plane, (m : Plane ⧸ Γ) = y-x ∧ ‖m‖ = dist y x := by
    let V := {m : Plane | (m : Plane ⧸ Γ) = y-x}
    have c : IsClosed V := isClosed_eq QuotientAddGroup.continuous_mk continuous_const
    have e : V.Nonempty := Quot.exists_rep (y-x)
    obtain ⟨z,k,t⟩ := c.exists_infDist_eq_dist e 0
    refine ⟨z,k,?_⟩
    rw [dist_eq_norm,QuotientAddGroup.norm_eq_infDist,t,dist_zero_left]
  choose L h b using a
  refine ⟨L,b,?_⟩
  intro y z
  have m : ‖((L y-L z:Plane) : Plane ⧸ Γ)‖ ≤ ‖L y-L z‖ :=
    QuotientAddGroup.norm_mk_le_norm
  rw [QuotientAddGroup.mk_sub,h,h,sub_sub_sub_cancel_right] at m
  rw [dist_eq_norm,dist_eq_norm]
  exact m

end SunHu.Defect
