import Orient.Design.Geometry
import Orient.Rigid.Plane

noncomputable section
open LJ LJ.Local Real
namespace Orient.Rec
open Concrete

lemma fit_columns (l θ : ℝ) {n : ℝ} (hn : 0 < n) :
    (2*n)⁻¹ • columns ((2*n) • rotP θ !₂[l,0])
      ((2*n) • rotP θ !₂[l/2,l*(√3/2)]) =
        (rotP θ !₂[l,0],rotP θ !₂[0,l]) := by
  have root : √3 ≠ 0 := by positivity
  have basis : (2:ℝ) • rotP θ !₂[l/2,l*(√3/2)] - rotP θ !₂[l,0] =
      √3 • rotP θ !₂[0,l] := by
    rw [← map_smul,← map_sub,← map_smul]
    apply congrArg (rotP θ)
    apply plane_ext <;> simp <;> ring
  apply Prod.ext
  · exact inv_smul_smul₀ (by positivity : 2*n ≠ 0) _
  change (2*n)⁻¹ • ((√3)⁻¹ • ((2:ℝ) • ((2*n) • _) - (2*n) • _)) = _
  rw [smul_comm (2:ℝ) (2*n),← smul_sub,basis,smul_comm (√3)⁻¹ (2*n),
    inv_smul_smul₀ (by positivity : 2*n ≠ 0),inv_smul_smul₀ root]

lemma columns_error {x y a b : Plane} {e n : ℝ} (hn : 0 < n)
    (hx : ‖x-a‖ ≤ 2*e) (hy : ‖y-b‖ ≤ 2*e) :
    frob ((2*n)⁻¹ • columns x y - (2*n)⁻¹ • columns a b) ≤ 4*e/n := by
  have eq : (2*n)⁻¹ • columns x y - (2*n)⁻¹ • columns a b =
      (2*n)⁻¹ • columns (x-a) (y-b) := by
    rw [← smul_sub]
    congr 1
    apply Prod.ext
    · rfl
    simp only [columns,Prod.snd_sub]
    module
  have nn : 0 ≤ e := by linarith only [hx,norm_nonneg (x-a)]
  have s : ‖(columns (x-a) (y-b)).2‖ ≤ 6*e := by
    unfold columns
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by norm_num))).trans ?_
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith only [hx,hy]
  rw [eq,frob,Prod.smul_fst,Prod.smul_snd,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity)]
  have t : ‖(columns (x-a) (y-b)).1‖ ≤ 2*e := hx
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,mul_pow,← mul_add,inv_pow,inv_mul_le_iff₀ (by positivity)]
  field_simp
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) t 2,
    pow_le_pow_left₀ (norm_nonneg _) s 2,sq_nonneg e]

lemma four_error {u v w z : Plane} {e : ℝ}
    (a : ‖u‖ ≤ e) (b : ‖v‖ ≤ e) (c : ‖w‖ ≤ e) (d : ‖z‖ ≤ e) :
    ‖(4:ℝ)⁻¹ • (u+v+w+z)‖ ≤ e := by
  rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith only [norm_add_le (u+v+w) z,norm_add_le (u+v) w,norm_add_le u v,a,b,c,d]

end Orient.Rec
