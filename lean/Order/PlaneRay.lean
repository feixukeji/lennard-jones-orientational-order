import Order.MotionPressure
import Orient.Rigid.ComplexPlane

noncomputable section
open LJ Real Filter Topology
namespace Orient.Vib.Mod
open Concrete Rigid

def planeRay (s : ℝ) (ξ : ℂ) (q v : Plane) (t : ℝ) :=
  s • Z.symm ((Z q + t • Z v)/(1+t • ξ))

lemma planeRay_derivatives (s : ℝ) (ξ : ℂ) (q v : Plane) :
    ∃ f : ℝ → Plane, ∃ u : Plane,
      (∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (planeRay s ξ q v) (f t) t) ∧
      HasDerivAt f u 0 ∧ ‖f 0‖ ≤ |s| *(‖v‖+‖ξ‖*‖q‖) ∧
      ‖u‖ ≤ 2*‖ξ‖*(|s| *(‖v‖+‖ξ‖*‖q‖)) := by
  let A := Z v - ξ*Z q
  let g (t : ℝ) := A/(1+t • ξ)^2
  have den := Line.affine (1:ℂ) ξ
  have first : ∀ᶠ t in 𝓝 (0:ℝ),
      HasDerivAt (fun w : ℝ => (Z q+w • Z v)/(1+w • ξ)) (g t) t := by
    filter_upwards [(den 0).continuousAt.eventually_ne (by simp : (1:ℂ)+(0:ℝ) • ξ ≠ 0)]
      with t ht
    have h := (Line.affine (Z q) (Z v) t).fun_div (den t) ht
    have eq : Z v*(1+t • ξ) - (Z q+t • Z v)*ξ = A := by
      simp only [A,Complex.real_smul]
      ring
    rw [eq] at h
    exact h
  have second : HasDerivAt g (-2*ξ*A) 0 := by
    convert (hasDerivAt_const (0:ℝ) A).fun_div ((den 0).fun_pow 2) (by simp) using 1
    norm_num
    ring
  let T := Z.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have bound : |s| * ‖A‖ ≤ |s| * (‖v‖+‖ξ‖*‖q‖) := by
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa only [norm_mul,LinearIsometryEquiv.norm_map] using norm_sub_le (Z v) (ξ*Z q)
  refine ⟨fun t => s • Z.symm (g t),s • Z.symm (-2*ξ*A),?_,?_,?_,?_⟩
  · exact first.mono fun t h => (T.hasFDerivAt.comp_hasDerivAt t h).const_smul s
  · exact (T.hasFDerivAt.comp_hasDerivAt 0 second).const_smul s
  · simpa only [g,zero_smul,add_zero,one_pow,div_one,norm_smul,Real.norm_eq_abs,
      LinearIsometryEquiv.norm_map] using bound
  rw [norm_smul,Real.norm_eq_abs,LinearIsometryEquiv.norm_map,norm_mul,norm_mul,norm_neg,
    Complex.norm_two,mul_left_comm]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

end Orient.Vib.Mod
