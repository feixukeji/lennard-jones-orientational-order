import Order.PinGradient

noncomputable section
open LJ LJ.Local Finset Real
namespace Orient.Vib.Pinned

theorem fan_descent {l : ℝ} {S : Set Plane} {x : Plane} (f : Fan l S x)
    (hl : 0 < l) (hq : f.tolerance ≤ 1/100) (z : Plane) (far : 6/5*l ≤ ‖z-x‖) :
    ∃ k, ‖z-f.v k‖ + l/5 ≤ ‖z-x‖ := by
  have pos : 0 < ‖z-x‖ := lt_of_lt_of_le (by positivity) far
  let u := ‖z-x‖⁻¹ • (z-x)
  have unit : ‖u‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp pos)
  obtain ⟨a,fit⟩ := f.fit hl (hq.trans (by norm_num))
  have axis : ‖rotP a u‖ = 1 := by rw [(rotP a).norm_map, unit]
  obtain ⟨p,hp,proj⟩ := exists_shell_inner axis
  obtain ⟨k,rfl⟩ := eu_surj p hp
  have ideal : √3/2 ≤ inner ℝ (pt (eu k)) (rotP a u) := by
    rw [show ev (eu k) = aLJ • pt (eu k) from pt_scale _ _, real_inner_smul_left,
      mul_comm _ aLJ] at proj
    exact le_of_mul_le_mul_left proj aLJ_pos
  have close : ‖f.edge a k - pt (eu k)‖ ≤ 7/100 := by
    rw [← dist_eq_norm]
    exact (fit k).trans (by linarith only [hq])
  have err := abs_real_inner_le_norm (f.edge a k - pt (eu k)) (rotP a u)
  rw [axis, mul_one, inner_sub_left] at err
  have root : (172:ℝ)/100 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have align : 78/100 ≤ inner ℝ (f.edge a k) (rotP a u) := by
    linarith only [ideal, root, (abs_le.mp (err.trans close)).1]
  rw [Fan.edge, (rotP a).inner_map_map, real_inner_smul_left, le_inv_mul_iff₀ hl] at align
  unfold u at align
  rw [real_inner_smul_right, le_inv_mul_iff₀ pos, real_inner_comm] at align
  have len := (abs_le.mp (Fan.abs_err hl ((f.errors k).1.trans hq))).2
  refine ⟨k, le_sub_iff_add_le.mp ?_⟩
  apply le_of_sq_le_sq _ (by linarith only [far, hl])
  rw [show z-f.v k = (z-x)-(f.v k-x) from (sub_sub_sub_cancel_right ..).symm,
    norm_sub_sq_real]
  linarith only [align, len, mul_le_mul_of_nonneg_right far hl.le, sq_nonneg l]

end Orient.Vib.Pinned
