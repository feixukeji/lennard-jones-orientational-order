import Orient.Vib.Gra.Twist

/-! Smoothing in a common chart. Averaging a column of a planar rotation
and normalizing recovers the rotation of the averaged matrix. Estimates
for neighbouring kernels use the squared norm of their difference. -/
noncomputable section
open LJ LJ.Local Orient.Rigid Finset Real
namespace Orient.Vib
namespace FrameAverage
variable {ι : Type} [Fintype ι]

def column (w : ι → ℝ) (u : ι → Plane) := ∑ i, w i • u i
def error (u : ι → Plane) (v : Plane) := ∑ i, ‖u i-v‖^2
def unit (x : Plane) := ‖x‖⁻¹ • x

lemma estimate (w : ι → ℝ) (u : ι → Plane) (v : Plane) :
    ‖column w u - (∑ i, w i) • v‖^2 ≤ (∑ i, w i ^ 2)*error u v := by
  have e : column w u - (∑ i, w i) • v = ∑ i, w i • (u i - v) := by
    simp only [column,smul_sub,sum_sub_distrib,sum_smul]
  rw [e]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_smul,Real.norm_eq_abs]
  simpa only [sq_abs,error] using
    sum_mul_sq_le_sq_mul_sq univ (fun i => |w i|) (fun i => ‖u i-v‖)

lemma difference (u : ι → Plane) (v : Plane) {w z : ι → ℝ}
    (hw : ∑ i, w i = 1) (hz : ∑ i, z i = 1) :
    ‖column w u-column z u‖^2 ≤ (∑ i, (w i-z i)^2)*error u v := by
  have h := estimate (w-z) u v
  simpa only [Pi.sub_apply,column,sub_smul,sum_sub_distrib,hw,hz,sub_self,zero_smul,sub_zero]
    using h

lemma unit_gap (x y : Plane) (hx : 1/2 ≤ ‖x‖) (hy : 1/2 ≤ ‖y‖) :
    ‖unit x - unit y‖ ≤ 4*‖x-y‖ := by
  have nx : ‖x‖ ≠ 0 := by linarith
  have ny : ‖y‖ ≠ 0 := by linarith
  have h : ‖x‖*‖unit x-unit y‖ ≤ 2*‖x-y‖ := by
    rw [← Real.norm_of_nonneg (norm_nonneg x),← norm_smul,smul_sub,
      show ‖x‖ • unit x = x from smul_inv_smul₀ nx x]
    apply (norm_sub_le_norm_sub_add_norm_sub x y _).trans
    have e : y-‖x‖ • unit y = (‖y‖-‖x‖) • unit y := by
      rw [sub_smul,show ‖y‖ • unit y = y from smul_inv_smul₀ ny y]
    rw [e,norm_smul,show ‖unit y‖ = 1 from norm_smul_inv_norm (norm_ne_zero_iff.mp ny),
      Real.norm_eq_abs,mul_one,abs_sub_comm]
    linarith [abs_norm_sub_norm_le x y]
  linarith [mul_le_mul_of_nonneg_right hx (norm_nonneg (unit x-unit y))]

structure Kernel (u : ι → Plane) (v : Plane) (r C : ℝ) where
  w : ι → ℝ
  mass : ∑ i, w i = 1
  square : (∑ i, w i ^ 2) * r^2 ≤ C
  small : C*error u v ≤ r^2/4

namespace Kernel
variable {u : ι → Plane} {v : Plane} {r C : ℝ}
    (a b : Kernel u v r C)

def direction := unit (column a.w u)
def angle := principalTurn E a.direction

lemma near : ‖column a.w u-v‖^2*r^2 ≤ C*error u v := by
  have p : 0 ≤ error u v := sum_nonneg fun i _ => sq_nonneg _
  have w := estimate a.w u v
  rw [a.mass,one_smul] at w
  linarith only [mul_le_mul_of_nonneg_right a.square p,
    mul_le_mul_of_nonneg_right w (sq_nonneg r)]

lemma lower (hr : 0 < r) (hv : ‖v‖ = 1) : 1/2 ≤ ‖column a.w u‖ := by
  have h : ‖column a.w u-v‖ ≤ 1/2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
    linarith only [a.near,a.small]
  have d := abs_norm_sub_norm_le (column a.w u) v
  rw [hv] at d
  linarith [(abs_le.mp (d.trans h)).1]

lemma norm_dir (hr : 0 < r) (hv : ‖v‖ = 1) : ‖a.direction‖ = 1 :=
  norm_smul_inv_norm (norm_pos_iff.mp (by linarith [a.lower hr hv]))

lemma rotate (hr : 0 < r) (hv : ‖v‖ = 1) : rotP a.angle E = a.direction :=
  (principal_spec norm_E (a.norm_dir hr hv)).1

lemma fit (hr : 0 < r) (hv : ‖v‖ = 1) :
    ‖a.direction-v‖^2*r^2 ≤ 16*C*error u v := by
  have h := unit_gap _ v (a.lower hr hv) (by linarith)
  rw [show unit v = v by simp [unit,hv]] at h
  have t := pow_le_pow_left₀ (norm_nonneg _) h 2
  unfold direction
  linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg r),a.near]

lemma angle_gap (hr : 0 < r) (hv : ‖v‖ = 1)
    (hd : (∑ i, (a.w i-b.w i)^2)*r^4 ≤ C) :
    (principalTurn a.direction b.direction)^2 * r^4 ≤ 64*C*error u v := by
  have p : 0 ≤ error u v := sum_nonneg fun i _ => sq_nonneg _
  have u1 := (principal_spec (a.norm_dir hr hv) (b.norm_dir hr hv)).2
  rw [norm_sub_rev] at u1
  have h := u1.trans (mul_le_mul_of_nonneg_left (unit_gap _ _
    (a.lower hr hv) (b.lower hr hv)) (by norm_num))
  have d := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at d
  have z := difference u v a.mass b.mass
  linarith only [mul_le_mul_of_nonneg_right hd p,
    mul_le_mul_of_nonneg_right d (by positivity : 0 ≤ r^4),
    mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ r^4)]

end Kernel
end FrameAverage
end Orient.Vib
