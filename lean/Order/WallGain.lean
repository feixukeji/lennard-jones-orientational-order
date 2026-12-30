import Orient.Rec.Reserve

noncomputable section
open LJ Real Filter
namespace Orient.Rec

theorem wall_gain (w : Window) : ∀ᶠ a in table w, ∀ i,
    let R := (a.R i:ℝ)
    8 ≤ R ∧ 8*a.c₂*a.β + a.C*(60*(400/a.η+5)^2*R^3) ≤ exp (-12)*(R/2)^8 := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun η _ _ _ _ _ _ => ?_
  filter_upwards [knobs_large (by decide : 14 < 26) 0,knobs_large (by decide : 20 < 26) 0]
    with h hB hc
  let K := 8*(h 20)⁻¹ + h 23*(60*(400/η+5)^2)
  filter_upwards [eventually_ge_atTop (8:ℝ),eventually_ge_atTop (256*exp 12*K)] with β hβ big
  intro t _ i R
  have one : 1 ≤ β := le_trans (by norm_num) hβ
  have bp : 0 < ⌈h 14⌉₊ := Nat.ceil_pos.mpr hB
  have le : β ≤ R :=
    (le_self_pow₀ one (by decide : (2:ℕ) ≠ 0)).trans ((Nat.le_ceil _).trans
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (pow_pos bp i))))
  refine ⟨hβ.trans le,?_⟩
  have hR := one.trans le
  have cube : β ≤ R^3 := le.trans (le_self_pow₀ hR (by decide))
  have bound : 256*exp 12*K ≤ R^5 := (big.trans le).trans (le_self_pow₀ hR (by decide))
  change 8*(h 20)⁻¹*β + h 23*(60*(400/η+5)^2*R^3) ≤ _
  calc
    _ ≤ K*R^3 := by
      unfold K
      rw [add_mul,mul_assoc (h 23)]
      exact add_le_add (mul_le_mul_of_nonneg_left cube (by positivity)) le_rfl
    _ ≤ _ := by
      rw [exp_neg,le_inv_mul_iff₀ (exp_pos _),div_pow,le_div_iff₀ (by norm_num)]
      linarith only [mul_le_mul_of_nonneg_right bound (pow_nonneg (zero_le_one.trans hR) 3)]

end Orient.Rec
