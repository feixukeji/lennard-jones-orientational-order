import Order.ShiftRing
import Order.TrialScale

noncomputable section
open LJ Real Filter
namespace Orient.Rec

theorem anchor_tuning (w : Window) (K : ℝ) (hk : 0 < K) :
    ∀ᶠ a in table w, ∀ i,
      20*a.ε*a.R i ≤ discRadius a i/8 ∧
      K*a.lam*(a.R i:ℝ)^(1/8:ℝ) ≤ discRadius a i/4 := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  have later := Concrete.after (by decide : 5 < 26) (fun h => 640*h 4)
    (by intro h j hj x; simp [Function.update_of_ne (show 4 ≠ j by omega)])
  filter_upwards [later, knobs_large (by decide : 4 < 26) 0,
    knobs_large (by decide : 14 < 26) 0, knobs_large (by decide : 18 < 26) 0]
    with h rate hc hB hlam
  have he : 0 < h 5 := lt_trans (by positivity) rate
  have small : 640*(h 5)⁻¹ ≤ (h 4)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ he, le_inv_mul_iff₀ hc, mul_comm]
    exact rate.le
  let M := K*(h 18)⁻¹
  have pos : 0 < M := mul_pos hk (inv_pos.mpr hlam)
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (h 4*(16*M))] with β hβ big
  intro _ _ i
  let R := ((⌈β^2⌉₊*⌈h 14⌉₊^i : ℕ) : ℝ)
  have sq : β^2 ≤ R := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.ceil_pos.mpr hB) i)))
  have hR : 1 ≤ R := (one_le_pow₀ hβ).trans sq
  have nn := zero_le_one.trans hR
  constructor
  · change 20*(h 5)⁻¹*R ≤ (h 4)⁻¹*R/4/8
    linarith only [mul_le_mul_of_nonneg_right small nn]
  have root : R^(1/8:ℝ) ≤ √R := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  have coeff : 16*M ≤ (h 4)⁻¹*√R :=
    (le_inv_mul_iff₀ hc).mpr (big.trans (Real.le_sqrt_of_sq_le sq))
  have bound := mul_le_mul_of_nonneg_right coeff (Real.sqrt_nonneg R)
  rw [mul_assoc (h 4)⁻¹, ← pow_two, Real.sq_sqrt nn] at bound
  change M*R^(1/8:ℝ) ≤ (h 4)⁻¹*R/4/4
  exact (mul_le_mul_of_nonneg_left root pos.le).trans (by linarith only [bound])

end Orient.Rec
