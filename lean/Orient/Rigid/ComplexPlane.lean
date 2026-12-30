import Orient.Rigid.Plane
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open LJ LJ.Local Set Metric MeasureTheory
open scoped Real
noncomputable section
namespace Orient.Rigid

def Z : Plane ≃ₗᵢ[ℝ] ℂ :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := fun x => ⟨x 0,x 1⟩
      map_add' := fun x y => rfl
      map_smul' := fun r x => by apply Complex.ext <;> simp
      norm_map' := fun x => by
        change ‖(⟨x 0,x 1⟩ : ℂ)‖ = ‖x‖
        apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
        rw [Complex.sq_norm, Complex.normSq_mk,norm_sq_coord]; ring }
    (by simp)

lemma Z_apply (x : Plane) : Z x = ⟨x 0, x 1⟩ := rfl

def W : Plane ≃ₗᵢ[ℝ] ℂ := Z.trans Complex.conjLIE

lemma W_apply (x : Plane) : W x = ⟨x 0, -x 1⟩ := rfl

lemma Z_rot (a : ℝ) (x : Plane) :
    Z (rotP a x) = circleMap 0 1 a * Z x := by
  apply Complex.ext <;> simp [Z_apply,circleMap,rotP_apply0,rotP_apply1]
  ring

def Hol (F : Plane → ℂ) (D : Set Plane) :=
  ∀ x ∈ D, DifferentiableAt ℂ (F ∘ Z.symm) (Z x)

variable {F : Plane → ℂ} {D : Set Plane}

lemma Hol.cont (h : Hol F D) : ContinuousOn F D := by
  intro x hx
  have hc := (h x hx).continuousAt.comp (Z.continuous.continuousAt (x := x))
  simpa [Function.comp_def] using hc.continuousWithinAt (s := D)

lemma Hol.translate (h : Hol F D) (x : Plane) (w : ℂ) (hw : x + Z.symm w ∈ D) :
    DifferentiableAt ℂ (fun v => F (x + Z.symm v)) w := by
  have hd : DifferentiableAt ℂ (F ∘ Z.symm) (Z x + w) := by simpa using h _ hw
  simpa [Function.comp_def] using hd.comp w ((differentiableAt_id (𝕜 := ℂ)).const_add (Z x))

lemma Hol.circles (h : Hol F D) {x : Plane} {r : ℝ} (sub : closedBall x r ⊆ D)
    {y : Plane} (hy : ‖y‖ ≤ r) :
    (∫ t in (0:ℝ)..2*π, F (x + rotP t y)) = (2*π) • F x := by
  let G (w : ℂ) := F (x + Z.symm (w * Z y))
  have hd : DifferentiableOn ℂ G (closedBall 0 |(1:ℝ)|) := by
    intro w hw
    have hm : x + Z.symm (w * Z y) ∈ D := by
      apply sub
      rw [mem_closedBall_zero_iff,abs_one] at hw
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,LinearIsometryEquiv.norm_map,
        norm_mul,LinearIsometryEquiv.norm_map]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans hy
    exact ((h.translate x _ hm).comp w (differentiableAt_id.mul_const (Z y))).differentiableWithinAt
  have he := (hd.diffContOnCl_ball Subset.rfl).circleAverage
  have hG (t : ℝ) : G (circleMap 0 1 t) = F (x + rotP t y) := by simp [G,← Z_rot]
  rw [Real.circleAverage_def] at he
  simp_rw [hG] at he
  rw [inv_smul_eq_iff₀ (by positivity : (2:ℝ)*π ≠ 0)] at he
  simpa [G] using he

end Orient.Rigid
