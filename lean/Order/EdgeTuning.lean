import Orient.Rec.Clean
import Orient.Design.Threshold

noncomputable section
open LJ Real Filter
namespace Orient.Rec

theorem edge_tuning (w : Window) : ∀ᶠ a in table w, 0 < a.C₁ ∧ 0 < a.c₁*a.τ ∧
    ∀ i, 10*a.b + 2*(a.C₁*a.lam*(a.R i:ℝ)^(1/8:ℝ))/2^(a.topBit i) ≤ a.c₁*a.τ := by
  have large : ∀ᶠ a in table w, 0 < a.C₁ ∧ 0 < a.c₁*a.τ ∧ 0 < a.lam ∧
      10*a.b ≤ a.c₁*a.τ/2 ∧ ∀ i, 1 ≤ (a.R i:ℝ) ∧
        (8*(a.C₁*a.lam)/(a.c₁*a.τ))^8 ≤ (a.R i:ℝ) := by
    apply table_iff.mpr
    refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
    have later := Concrete.after (by decide : 9 < 26) (fun h => 20*h 8*h 7) (by
      intro h j hj x
      simp [Function.update_of_ne (by omega : 8 ≠ j),Function.update_of_ne (by omega : 7 ≠ j)])
    filter_upwards [later,knobs_large (by decide : 7 < 26) 0,knobs_large (by decide : 8 < 26) 0,
      knobs_large (by decide : 13 < 26) 0,knobs_large (by decide : 14 < 26) 0,
      knobs_large (by decide : 18 < 26) 0] with h limit ht hc hC hB hl
    have hb : 0 < h 9 := lt_trans (by positivity) limit
    have small : 10*(h 9)⁻¹ ≤ (h 8)⁻¹*(h 7)⁻¹/2 := by
      field_simp
      linarith only [limit]
    let K := 8*(h 13*(h 18)⁻¹)/((h 8)⁻¹*(h 7)⁻¹)
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (K^8)] with β hβ big
    intro t _
    refine ⟨hC,mul_pos (inv_pos.mpr hc) (inv_pos.mpr ht),inv_pos.mpr hl,small,fun i => ?_⟩
    have bp : 0 < ⌈h 14⌉₊ := Nat.ceil_pos.mpr hB
    have le : β ≤ ((⌈β^2⌉₊*⌈h 14⌉₊^i:ℕ):ℝ) :=
      (le_self_pow₀ hβ (by decide : (2:ℕ) ≠ 0)).trans ((Nat.le_ceil _).trans
        (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (pow_pos bp _))))
    exact ⟨hβ.trans le,big.trans le⟩
  filter_upwards [large] with a ha
  obtain ⟨hC,hc,hl,small,big⟩ := ha
  refine ⟨hC,hc,fun i => ?_⟩
  let R := (a.R i:ℝ)
  let T := (2:ℝ)^a.topBit i
  have hr : 1 ≤ R := (big i).1
  have rp : 0 < R := zero_lt_one.trans_le hr
  have dyadic : R^(3/4:ℝ) ≤ T*2 := by
    have d := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊R^(3/4:ℝ)⌋₊
    rw [pow_succ] at d
    refine (Nat.lt_floor_add_one (R^(3/4:ℝ))).le.trans ?_
    unfold T Params.topBit
    exact_mod_cast Nat.succ_le_of_lt d
  have coeff : 8*(a.C₁*a.lam)/(a.c₁*a.τ) ≤ R^(1/8:ℝ) := by
    have u := Real.rpow_le_rpow (by positivity) (big i).2 (by norm_num : (0:ℝ) ≤ 1/8)
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 8*(a.C₁*a.lam)/(a.c₁*a.τ))] at u
    norm_num at u
    exact u
  have bound : 8*(a.C₁*a.lam)*R^(1/8:ℝ) ≤ a.c₁*a.τ*(T*2) := by
    refine (mul_le_mul_of_nonneg_right ((div_le_iff₀' hc).mp coeff) (by positivity)).trans ?_
    rw [mul_assoc (a.c₁*a.τ),← Real.rpow_add rp]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hr
      (by norm_num : (1:ℝ)/8+1/8 ≤ 3/4)).trans dyadic) hc.le
  refine (add_le_add small ?_).trans_eq (add_halves (a.c₁*a.τ))
  change 2*(a.C₁*a.lam*R^(1/8:ℝ))/T ≤ _
  rw [div_le_iff₀ (by unfold T; positivity)]
  linarith only [bound]

end Orient.Rec
