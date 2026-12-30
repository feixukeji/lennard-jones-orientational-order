import Orient.External
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Accretive determinant comparison by volume of an ellipsoid. -/
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Orient.Couple
variable {d : ℕ}

private theorem det_compare (S M : Vec d →ₗ[ℝ] Vec d)
    (hs : S.IsSymmetric) (hn : ∀ x, 0 ≤ ⟪S x,x⟫)
    (hle : ∀ x, ⟪S x,x⟫ ≤ ⟪M x,x⟫) {c : ℝ} (hc : 0 < c)
    (hm : ∀ x, c * ‖x‖^2 ≤ ⟪M x,x⟫) : |LinearMap.det S| ≤ |LinearMap.det M| := by
  have hinj : Function.Injective M := by
    intro x y hxy
    by_contra h
    have hu := hm (x-y)
    rw [map_sub,hxy,sub_self,inner_zero_left] at hu
    exact (mul_pos hc (sq_pos_of_pos (norm_sub_pos_iff.mpr h))).not_ge hu
  have hsur := LinearMap.surjective_of_injective hinj
  let U := {x | ⟪M x,x⟫ < 1}
  have hp : 0 < volume U := by
    have hM := M.continuous_of_finiteDimensional
    exact (isOpen_lt (show Continuous fun x => ⟪M x,x⟫ by fun_prop)
      continuous_const).measure_pos volume
      (show U.Nonempty from ⟨0,by simp [U]⟩)
  have hf : volume U ≠ ⊤ := by
    have hu : U ⊆ closedBall 0 (1/c+1) := by
      intro x hx
      rw [mem_closedBall_zero_iff]
      have h : ‖x‖^2 ≤ 1/c := (le_div_iff₀ hc).mpr
        (by rw [mul_comm]; exact (hm x).trans (le_of_lt hx))
      nlinarith [sq_nonneg (‖x‖-1)]
    exact ne_top_of_le_ne_top (isCompact_closedBall _ _).measure_ne_top (measure_mono hu)
  have hsub : S '' U ⊆ M '' U := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy⟩ := hsur (S x)
    refine ⟨y,?_,hy⟩
    have h := hn (x-y)
    rw [map_sub, inner_sub_left,inner_sub_right,inner_sub_right,
      hs y x,real_inner_comm (S x) y, ← hy] at h
    change ⟪M x,x⟫ < 1 at hx
    change ⟪M y,y⟫ < 1
    linarith [hle x,hle y,congrArg (fun z => ⟪z,x⟫) hy]
  have hh : volume (S '' U) ≤ volume (M '' U) := measure_mono hsub
  rw [Measure.addHaar_image_linearMap, Measure.addHaar_image_linearMap] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp
    ((ENNReal.mul_le_mul_iff_left hp.ne' hf).mp hh)

private theorem det_adj (M : Vec d →ₗ[ℝ] Vec d) :
    LinearMap.det (LinearMap.adjoint M) = LinearMap.det M := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose,
    LinearMap.det_toMatrix, star_trivial]

abbrev EndL (d : ℕ) := Vec d →L[ℝ] Vec d

def factor (D : EndL d) := |(ContinuousLinearMap.id ℝ (Vec d) + D).det|

private def pairOp (T : EndL d) :=
  (LinearMap.adjoint (LinearMap.id + T.toLinearMap)).comp (LinearMap.id - T.toLinearMap)

private lemma pair_det (T : EndL d) :
    |LinearMap.det (pairOp T)| = factor T * factor (-T) := by
  rw [pairOp, LinearMap.det_comp,det_adj,abs_mul, sub_eq_add_neg]
  rfl

private lemma pair_inner (T : EndL d) (x y : Vec d) :
    ⟪pairOp T x, y⟫ = ⟪x,y⟫ + ⟪x,T y⟫ - (⟪T x,y⟫ + ⟪T x,T y⟫) := by
  simp only [pairOp, LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.add_apply, inner_sub_left, inner_add_right,
    ContinuousLinearMap.coe_coe]
  ring

private lemma pair_quad (T : EndL d) (x : Vec d) :
    ⟪pairOp T x,x⟫ = ‖x‖^2 - ‖T x‖^2 := by
  rw [pair_inner, real_inner_comm (T x) x, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  ring

theorem factor_pair {D A : EndL d} (hs : D.toLinearMap.IsSymmetric)
    (hd : ‖D‖ ≤ 1) (ha : ‖A‖ < 1) :
    factor D * factor (-D) ≤ factor (A.comp D) * factor ((-A).comp D) := by
  rw [show (-A).comp D = -(A.comp D) by ext; simp, ← pair_det, ← pair_det]
  have hD (x) : ‖D x‖ ≤ ‖x‖ := (D.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hd)
  refine det_compare _ _ ?_ ?_ ?_ (c := 1 - ‖A‖^2)
    (by nlinarith [norm_nonneg A]) ?_
  · intro x y
    rw [real_inner_comm (pairOp D y) x, pair_inner, pair_inner]
    have hx : ⟪D x,y⟫ = ⟪x,D y⟫ := hs x y
    have hy : ⟪D y,x⟫ = ⟪y,D x⟫ := hs y x
    rw [hx,hy,real_inner_comm x y,real_inner_comm (D x) (D y)]
    ring
  · intro x
    rw [pair_quad]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hD _) _)
  · intro x
    rw [pair_quad,pair_quad]
    exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) ((A.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) ha.le)) _) _
  · intro x
    rw [pair_quad,sub_mul,one_mul,← mul_pow]
    exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) ((A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hD x) (norm_nonneg _))) _) _

end Orient.Couple
