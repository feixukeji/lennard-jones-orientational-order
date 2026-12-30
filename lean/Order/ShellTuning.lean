import Order.AnchorTuning
import Order.GridDisc

noncomputable section
open LJ Real Filter
namespace Orient.Rec

theorem shell_tuning (w : Window) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ a in table w,
      (∀ i, 1000*Concrete.Code.threshold a ≤ (a.R i:ℝ) ∧ 10^8 ≤ a.cz*a.R i) ∧
      10^8*a.ε ≤ a.cz ∧
      (∀ E : ℝ, 0 ≤ E → E < 20*a.geometryBound*a.c₂ → 10^18*(√(576*C)*√E) ≤ a.cz) ∧
      ∀ j, Vib.TightCoverage (a.tol j) := by
  have tight : ∀ᶠ a in table w, ∀ j, Vib.TightCoverage (a.tol j) := by
    obtain ⟨q, hq, charts⟩ := Vib.tight_coverage Rigid.charts
    filter_upwards [Concrete.Code.fine_enough w hq one_pos] with a fine j
    obtain ⟨pos, le, _⟩ := fine.2.2.2 j
    exact charts _ pos le
  simp only [← and_assoc]
  refine eventually_and.mpr ⟨?_, tight⟩
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  have eps := Concrete.after (by decide : 5 < 26) (fun h => 10^8*h 4) (by
    intro h j hj x
    simp [Function.update_of_ne (by omega : 4 ≠ j)])
  have gain := Concrete.after (by decide : 20 < 26)
    (fun h => 10^36*576*C*20*h 15*(h 4)^2) (by
      intro h j hj x
      simp [Function.update_of_ne (by omega : 4 ≠ j), Function.update_of_ne (by omega : 15 ≠ j)])
  filter_upwards [eps, gain, knobs_large (by decide : 4 < 26) 0,
    knobs_large (by decide : 14 < 26) 0, knobs_large (by decide : 15 < 26) 0]
    with h rate cost hz hB geom
  have he : 0 < h 5 := lt_trans (by positivity) rate
  have hp : 0 < h 20 := lt_trans (by positivity) cost
  have small : 10^8*(h 5)⁻¹ ≤ (h 4)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ he, le_inv_mul_iff₀ hz, mul_comm]
    exact rate.le
  have coeff : 10^36*(576*C)*(20*h 15*(h 20)⁻¹) ≤ ((h 4)⁻¹)^2 := by
    field_simp
    linarith only [cost]
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (1000*(10000*(1+h 6))),
    eventually_ge_atTop (h 4*10^8)] with β hβ large big
  intro _ _
  refine ⟨⟨fun i => ?_, small⟩, fun E hE bound => ?_⟩
  · have grow : β ≤ ((⌈β^2⌉₊*⌈h 14⌉₊^i : ℕ) : ℝ) :=
      (le_self_pow₀ hβ (by decide : (2:ℕ) ≠ 0)).trans ((Nat.le_ceil _).trans
        (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (pow_pos (Nat.ceil_pos.mpr hB) i))))
    exact ⟨large.trans grow, (le_inv_mul_iff₀ hz).mpr (big.trans grow)⟩
  change E < 20*h 15*(h 20)⁻¹ at bound
  change 10^18*(√(576*C)*√E) ≤ (h 4)⁻¹
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow (√(576*C)), Real.sq_sqrt (by positivity), Real.sq_sqrt hE]
  linarith only [coeff, mul_le_mul_of_nonneg_left bound.le hc.le]

end Orient.Rec
