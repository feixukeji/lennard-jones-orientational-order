import Order.ShieldLine

noncomputable section
open LJ Real Filter Topology
namespace Orient.Vib.Mod
open Concrete

theorem retention_line :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ r : ℝ, 1/4 ≤ r → ∀ x v : Plane, ∃ d e,
      Line (fun t : ℝ => cap r ‖x+t • v‖) d e ∧
      |d| ≤ K*‖v‖ ∧ |e| ≤ (K*‖v‖)^2 ∧
      (‖x‖ < r → d = 0 ∧ e = 0) := by
  obtain ⟨K,m,hK,bound⟩ := bump_line
  have kp := zero_lt_one.trans_le hK
  refine ⟨8*K,by linarith,?_⟩
  intro r hr x v
  have rp : 0 < r := by linarith
  by_cases small : ‖x‖ < r
  · refine ⟨0,0,(Line.const 1).congr ?_,by rw [abs_zero]; positivity,
      by rw [abs_zero]; positivity,fun _ => ⟨rfl,rfl⟩⟩
    have cont : ContinuousAt (fun t : ℝ => ‖x+t • v‖) 0 := by fun_prop
    filter_upwards [cont.eventually (gt_mem_nhds (show ‖x+(0:ℝ) • v‖ < r by simpa))] with t ht
    exact fall_one (by linarith : r < 2*r) ht.le
  obtain ⟨d,e,line,hd,he⟩ := bound 1 le_rfl (r⁻¹ • x) (r⁻¹ • v)
  simp only [log_one,add_zero,one_pow,mul_one,inv_one] at hd he
  have eq (t : ℝ) : cap r ‖x+t • v‖ = bump (r⁻¹ • x + t • (r⁻¹ • v)) := by
    rw [bump_scale rp,smul_add,smul_comm r⁻¹ t]
  have factor : 1-bump (r⁻¹ • x)+1 ≤ 2 := by
    have nn : 0 ≤ bump (r⁻¹ • x) := (step_unit _).1
    linarith
  have scale : K * ‖r⁻¹ • v‖ ≤ K * (4*‖v‖) := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr rp).le]
    have ri : r⁻¹ ≤ 4 := by simpa using inv_anti₀ (by norm_num) hr
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ri (norm_nonneg v)) kp.le
  refine ⟨d,e,line.congr (.of_forall eq),?_,?_,fun h => (small h).elim⟩
  · refine (hd.trans (mul_le_mul_of_nonneg_left factor (by positivity))).trans ?_
    linarith only [scale]
  refine (he.trans (mul_le_mul_of_nonneg_left factor (sq_nonneg _))).trans ?_
  linarith only [pow_le_pow_left₀ (by positivity) scale 2,sq_nonneg (K*‖v‖)]

end Orient.Vib.Mod
