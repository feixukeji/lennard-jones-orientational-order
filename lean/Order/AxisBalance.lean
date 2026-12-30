import Order.AxisMean

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

lemma axis_error (a : G.Angles) :
    spokeError G.fans a =
      (∑ s, ‖l⁻¹ • G.fans.step s‖^2) + Fintype.card G.Sites -
        2*⟪pt (eu 0),G.meanAxis a⟫ := by
  have each (s : G.Sites) : G.fans.mismatch a s ^ 2 =
      ‖l⁻¹ • G.fans.step s‖^2 + 1 -
        2*⟪pt (eu 0),G.localAxes a s (l⁻¹ • G.fans.step s)⟫ := by
    rw [Fans.mismatch,← (G.localAxes a s).norm_map,map_sub,G.local_first,
      norm_sub_sq_real,LinearIsometryEquiv.norm_map,show ‖pt (eu 0)‖ = 1 from Rigid.unit_norm 0,
      real_inner_comm]
    ring
  rw [← G.fans.mismatch_sum,meanAxis,_root_.inner_sum]
  simp only [each,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    mul_one,← mul_sum]

lemma axis_optimal (a a' : G.Angles)
    (eq : G.meanAxis a' = ‖G.meanAxis a‖ • pt (eu 0)) :
    G.balanced a' ∧ spokeError G.fans a' ≤ spokeError G.fans a := by
  constructor
  · have h := (G.meanAxis_eq a').symm.trans eq
    rw [show pt (eu 0) = Rigid.E from Rigid.unit_eq 0] at h
    simpa [balanced,PiLp.add_apply,PiLp.smul_apply,rotJ_apply1,Rigid.E] using
      congrArg (fun v : Plane => v 1) h
  have unit : ‖pt (eu 0)‖ = 1 := Rigid.unit_norm 0
  have bound := abs_real_inner_le_norm (pt (eu 0)) (G.meanAxis a)
  rw [unit,one_mul] at bound
  rw [G.axis_error,G.axis_error,eq,real_inner_smul_right,real_inner_self_eq_norm_sq,
    unit,one_pow,mul_one]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left ((le_abs_self _).trans bound) (by norm_num)) _

end Orient.Vib.Pinned.Net
