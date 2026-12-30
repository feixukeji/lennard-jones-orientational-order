import Orient.Design.Geometry
import Orient.Rigid.Plane

noncomputable section
open LJ LJ.Local Real
namespace Orient.Rec
open Concrete

def basisFit (l θ : ℝ) : Plane × Plane :=
  (rotP θ !₂[l,0],rotP θ !₂[0,l])

theorem closest_polar {l : ℝ} (hl : 0 ≤ l) (F : Plane × Plane) (θ : ℝ) :
    let α := Complex.arg ⟨F.1 0+F.2 1,F.1 1-F.2 0⟩
    frob (F-basisFit l α) ≤ frob (F-basisFit l θ) := by
  let z : ℂ := ⟨F.1 0+F.2 1, F.1 1-F.2 0⟩
  have proj (t : ℝ) : z.re*cos t + z.im*sin t = ‖z‖*cos (z.arg-t) := by
    rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z, cos_sub]
    ring
  have cost (t : ℝ) :
      ‖(F-basisFit l t).1‖^2 + ‖(F-basisFit l t).2‖^2 =
        ‖F.1‖^2 + ‖F.2‖^2 + 2*l^2 - 2*l*(‖z‖*cos (z.arg-t)) := by
    rw [← proj]
    simp [basisFit, z, norm_sq_coord, rotP_apply0, rotP_apply1]
    linear_combination 2*l^2 * Real.sin_sq_add_cos_sq t
  change frob (F-basisFit l z.arg) ≤ frob (F-basisFit l θ)
  unfold frob
  apply Real.sqrt_le_sqrt
  rw [cost, cost, sub_self, cos_zero, mul_one]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (norm_nonneg z) (cos_le_one _)) (by positivity)) _

end Orient.Rec
