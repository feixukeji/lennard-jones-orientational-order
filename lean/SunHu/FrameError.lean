import SunHu.AtlasComponent
open LJ LJ.Local Real Finset
open scoped Classical
noncomputable section
namespace SunHu.Rigid

theorem norm_toC (v : Plane) : ‖toC v‖ = ‖v‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
  rw [Complex.sq_norm,Complex.normSq_apply,norm_sq_coord]
  simp [toC,pow_two]

theorem sixth_rotation (v : Plane) : sixth (rot6 v) = sixth v := by
  have e := congrArg toC (rotP_add_third 0 v)
  rw [toC_rotP,toC_rotP,zero_add,Complex.ofReal_zero,zero_mul,Complex.exp_zero,
    one_mul] at e
  have z : Complex.exp (((π/3:ℝ):ℂ)*Complex.I)^6 = 1 := by
    rw [←Complex.exp_nat_mul,show ((6:ℕ):ℂ)*(((π/3:ℝ):ℂ)*Complex.I) =
       2*π*Complex.I by push_cast;ring,Complex.exp_two_pi_mul_I]
  rw [sixth,sixth,unitBond,unitBond,norm_toC,norm_toC,rot6.norm_map,←e,
    mul_div_assoc,mul_pow,z,one_mul]

theorem sixth_turn (k : Fin 6) (v : Plane) : sixth (turn k v) = sixth v := by
  unfold turn
  induction k.val with
  | zero => rfl
  | succ n ih => rw [rp,sixth_rotation,ih]

theorem nearest {l : ℝ} (lp : 0 < l) (a : Plane) :
    ∃ w : Plane, ‖w‖ = l ∧ ‖a-w‖ = |‖a‖-l| := by
  by_cases e : a = 0
  · let v : Plane := !₂[l,0]
    have h : ‖v‖ = l := by
      apply (pow_left_inj₀ (norm_nonneg _) lp.le two_ne_zero).mp
      rw [norm_sq_coord]
      simp [v]
    exact ⟨v,h,by simp [e,h,abs_of_pos lp]⟩
  refine ⟨(l/‖a‖) • a,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_mul_cancel₀ _
      (norm_ne_zero_iff.mpr e)]
  · rw [show a - (l/‖a‖) • a = (1-l/‖a‖) • a by rw [sub_smul,one_smul],
      norm_smul,Real.norm_eq_abs,show (1-l/‖a‖) = (‖a‖-l)/‖a‖ by
        rw [sub_div,div_self (norm_ne_zero_iff.mpr e)],abs_div,abs_of_nonneg (norm_nonneg a),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr e)]

theorem radial_error {v : Plane} {l q : ℝ} (p : 0 < l) (h : lengthOK l q v) :
    |‖v‖-l| ≤ q*l := by
  have e := squared p h
  rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) p)] at e
  apply le_of_mul_le_mul_right _ p
  linarith [mul_nonneg (abs_nonneg (‖v‖-l)) (norm_nonneg v)]

theorem squared_ray {l : ℝ} {v w : Plane} (p : 0 < l) (n : v ≠ 0) (t : ‖w‖ = l) :
    l^2*‖sixth v-sixth w‖^2 ≤ 144*‖v-w‖^2 := by
  have u := unitBond_unit (show w ≠ 0 from norm_ne_zero_iff.mp (show 0 < ‖w‖ from t.symm ▸ p).ne')
  have k := compare_ray n u p
  have e : (l:ℂ)*unitBond w = toC w := by
    rw [unitBond,norm_toC,t,mul_div_cancel₀ _ (by exact_mod_cast p.ne')]
  have s : toC v - toC w = toC (v-w) := by apply Complex.ext <;> simp [toC]
  rw [e,s,norm_toC] at k
  rw [←mul_pow]
  apply (pow_le_pow_left₀ (by positivity) k 2).trans
  rw [mul_pow]
  norm_num

end SunHu.Rigid

