import Orient.Rec.Active

noncomputable section
open LJ Real Filter
namespace Orient.Rec
open Concrete

def discRadius (a : Params) (i : ℕ) := a.cz * a.R i / 4

theorem exit_tuning (w : Window) : ∀ᶠ a in table w, 0 < a.cz ∧
    (∀ t ∈ Set.Icc a.tlo a.thi, a.cz ≤ Exp.ell a.w.m a.w.n t) ∧
    8*a.c₂ ≤ Real.pi*a.cz^2*a.κ/32 ∧ 1 ≤ a.c₂*a.β := by
  obtain ⟨K,hK⟩ := interval w
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  have gain := after (by decide : 20 < 26) (fun h => 256*(h 4)^2*h 19) (by
    intro h i hi x
    simp [Function.update_of_ne (by omega : 4 ≠ i),Function.update_of_ne (by omega : 19 ≠ i)])
  filter_upwards [gain,knobs_large (by decide : 4 < 26) (max 0 K),
    knobs_large (by decide : 19 < 26) 0] with h hg hc hk
  have cz := lt_of_le_of_lt (le_max_left _ _) hc
  have c : 0 < h 20 := lt_of_le_of_lt (by positivity) hg
  filter_upwards [eventually_ge_atTop (h 20)] with β hb
  intro t _
  refine ⟨inv_pos.mpr cz,fun u hu => ?_,?_,?_⟩
  · change (h 4)⁻¹ ≤ Exp.ell w.m w.n u
    rw [inv_le_iff_one_le_mul₀ cz,mul_comm]
    exact (hK _ ((le_max_right _ _).trans hc.le)).pos u hu
  · change 8*(h 20)⁻¹ ≤ π*((h 4)⁻¹)^2*(h 19)⁻¹/32
    field_simp
    linarith only [hg,mul_le_mul_of_nonneg_right (show 1 ≤ π by linarith [pi_gt_three]) c.le]
  · change 1 ≤ (h 20)⁻¹ * β
    rw [le_inv_mul_iff₀ c,mul_one]
    exact hb

lemma disc_room {r : Run} {p : Period} {j i : ℕ} {X : Cloud}
    (hx : r.admissible j p X) (hb : 1 < r.a.B) (hij : i ≤ j)
    (hcz : 0 < r.a.cz) (le : r.a.cz ≤ r.spacing j) :
    0 < discRadius r.a i ∧ 4 * discRadius r.a i < p.L ∧
      2 * discRadius r.a i ≤ 524288 * step r j i := by
  have pos : 0 < (r.a.R i:ℝ) := by exact_mod_cast R_pos hx hb i
  have mono : r.a.R i ≤ r.a.R j := Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega : 0 < r.a.B) hij)
  have scale := mul_le_mul_of_nonneg_left le pos.le
  have grow := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr mono) (Code.spacing_pos hx).le
  unfold discRadius step
  rw [hx.1,Params.M,Nat.cast_mul,Nat.cast_ofNat]
  refine ⟨by positivity,?_,?_⟩ <;> linarith only [scale,grow,mul_pos hcz pos]

end Orient.Rec
