import Order.TestLengths
import Orient.Rec.Reserve

noncomputable section
open LJ Real Filter
namespace Orient.Rec

private lemma read_growth {s c : ℝ} (hs : 1 ≤ s) (hc : 32 ≤ c) :
    (32 + 8*log s + 5*c) * (1+log s)^2 ≤ 6*1728*c*s^(1/4:ℝ) := by
  have sp := zero_lt_one.trans_le hs
  have nn := log_nonneg hs
  have growth : 1+log s ≤ 12*s^(1/12:ℝ) := by
    have h := log_le_sub_one_of_pos (Real.rpow_pos_of_pos sp (1/12:ℝ))
    rw [log_rpow sp] at h
    linarith only [h]
  have cube : (1+log s)^3 ≤ 1728*s^(1/4:ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) growth 3).trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast sp.le]
    norm_num
  have cost : 32 + 8*log s + 5*c ≤ 6*c*(1+log s) := by
    linarith only [hc, nn, mul_le_mul_of_nonneg_right hc nn]
  calc
    _ ≤ 6*c*(1+log s)*(1+log s)^2 := mul_le_mul_of_nonneg_right cost (sq_nonneg _)
    _ = 6*c*(1+log s)^3 := by ring
    _ ≤ 6*c*(1728*s^(1/4:ℝ)) := mul_le_mul_of_nonneg_left cube (by linarith only [hc])
    _ = _ := by ring

theorem read_budget (w : Window) (K : ℝ) (hk : 0 < K) :
    ∀ᶠ a in table w, ∀ n h : ℕ, 0 < h → h ≤ n →
      let s := relativeSize n h
      (readCost n h + 5*a.c₂*a.β) * (1+log s)^2 ≤
        a.β*a.geometryBound⁻¹/4 * (a.lam^2*s^(1/4:ℝ) / K) := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  have later := Concrete.after (by decide : 20 < 26)
    (fun f => 4*6*1728*K*f 15*(f 18)^2) (by
      intro f j hj x
      simp [Function.update_of_ne (by omega : 15 ≠ j), Function.update_of_ne (by omega : 18 ≠ j)])
  filter_upwards [later, knobs_large (by decide : 15 < 26) 0,
    knobs_large (by decide : 18 < 26) 0] with f rate geom scale
  have pos : 0 < f 20 := lt_trans (by positivity) rate
  have coeff : 6*1728*(f 20)⁻¹ ≤ (f 15)⁻¹/4 * (((f 18)⁻¹)^2 / K) := by
    field_simp
    linarith only [rate]
  filter_upwards [eventually_ge_atTop (f 20*32)] with β big
  have large : 32 ≤ (f 20)⁻¹*β := (le_inv_mul_iff₀ pos).mpr big
  have bp : 0 < β := lt_of_lt_of_le (by positivity) big
  intro _ _ n h hh hn s
  have one : 1 ≤ s :=
    (one_le_div (Nat.cast_pos.mpr hh : (0:ℝ) < h)).mpr (Nat.cast_le.mpr hn)
  change (32 + 8*log s + 5*(f 20)⁻¹*β) * (1+log s)^2 ≤
    β*(f 15)⁻¹/4 * (((f 18)⁻¹)^2*s^(1/4:ℝ) / K)
  rw [mul_assoc 5]
  refine (read_growth one large).trans ?_
  have weight : 0 ≤ β*s^(1/4:ℝ) := mul_nonneg bp.le (Real.rpow_nonneg (zero_le_one.trans one) _)
  calc
    _ = 6*1728*(f 20)⁻¹ * (β*s^(1/4:ℝ)) := by ring
    _ ≤ (f 15)⁻¹/4 * (((f 18)⁻¹)^2 / K) * (β*s^(1/4:ℝ)) :=
      mul_le_mul_of_nonneg_right coeff weight
    _ = _ := by ring

end Orient.Rec
