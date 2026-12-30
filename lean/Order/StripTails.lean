import Order.StripPowers

noncomputable section
open LJ Real Filter
namespace Orient.Swap.Str
open Concrete

theorem strip_tails (w : Window) {K : ℝ} (hk : 0 < K) :
    ∀ᶠ a in table w, Numeric a → ∀ j k, k ≤ last a j → 0 < width (a.R j) k →
      let R := a.R j
      6*(K/(width R k:ℝ)^3)*(100*(R:ℝ))^2*(2*size a j)^2 ≤ 1 := by
  let D := 6*K*100^2*4*40^3
  have raw : ∀ᶠ a in table w, (D*a.C^2)^8 ≤ a.β := by
    apply table_iff.mpr
    refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => .of_forall fun f => ?_
    filter_upwards [eventually_ge_atTop ((D*(f 23)^2)^8)] with β large
    exact fun _ _ => large
  filter_upwards [raw,all_levels w 48 (fun _ => 1)] with a big levels
  intro num j k level hw R
  let r := root8 R
  let t := 1+(k:ℝ)
  have rp : 0 ≤ r := by unfold r root8; positivity
  have power : r^8 = R := root8_pow R
  have coeff : D*a.C^2 ≤ r :=
    le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) rp
      ((big.trans (radius_ge num j)).trans_eq power.symm)
  have scale : t^6 ≤ r := by
    apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) rp
    rw [← pow_mul,power,show 6*8 = 48 from rfl]
    have bound : (1+k)^48 ≤ R := by simpa only [one_mul] using levels num j k level
    unfold t
    exact_mod_cast bound
  have beta : a.β ≤ r^4 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [← pow_mul,show 4*2 = 8 from rfl,power]
    exact initial_le num j
  have bp : 0 < a.β := by
    have cp := zero_lt_one.trans_le num.big
    exact lt_of_lt_of_le (by unfold D; positivity) big
  have sq : size a j ^ 2 = a.C^2*a.β*r^2 := by
    change (a.C*√a.β*r)^2 = _
    rw [mul_pow,mul_pow,sq_sqrt bp.le]
  have bound : 6*K*100^2*4*size a j^2*(40*t^2)^3 ≤ (R:ℝ) := by
    calc
      _ = D*a.C^2*t^6*a.β*r^2 := by rw [sq]; unfold D; ring
      _ ≤ r*r*r^4*r^2 := by gcongr
      _ = r^8 := by ring
      _ = _ := power
  have widthBound : (R:ℝ) ≤ 40*t^2*width R k := width_lower hw
  have wp : 0 < (width R k:ℝ) := Nat.cast_pos.mpr hw
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_one (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (40*t^2)^3 by unfold t; positivity)
  linarith only [mul_le_mul_of_nonneg_right bound (sq_nonneg (R:ℝ)),
    pow_le_pow_left₀ (Nat.cast_nonneg _) widthBound 3]

end Orient.Swap.Str
