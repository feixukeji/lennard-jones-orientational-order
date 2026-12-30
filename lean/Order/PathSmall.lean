import Order.StripPowers
import Orient.Swap.Str.Smooth

noncomputable section
open LJ Real Filter
namespace Orient.Swap.Str
open Concrete

theorem path_small (w : Window) {B d : ℝ} (hb : 1 ≤ B) (hd : 0 < d) :
    ∀ᶠ a in table w, Numeric a → ∀ j k, k ≤ last a j → 0 < width (a.R j) k →
      ∀ l : ℝ, d ≤ l →
      a.τ ≤ a.pairTol ∧
      10*size a j ≤ a.pairTol * √a.β * l * a.R j ∧
      100*(B/(width (a.R j) k:ℝ))*size a j ≤ a.pairTol * √a.β * l := by
  have raw : ∀ᶠ a in table w, a.τ ≤ a.pairTol ∧ 0 < a.pairTol ∧
      (4000*B*a.C/(a.pairTol*d))^8 ≤ a.β := by
    apply table_iff.mpr
    refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
    have order := after (by decide : 7 < 26) (fun f => f 3) (by
      intro f i hi x
      exact Function.update_of_ne (by omega : 3 ≠ i) _ _)
    filter_upwards [order,knobs_large (by decide : 3 < 26) 0] with f lt pos
    filter_upwards [eventually_ge_atTop ((4000*B*f 23/((f 3)⁻¹*d))^8)] with β big
    exact fun _ _ => ⟨inv_anti₀ pos lt.le,inv_pos.mpr pos,big⟩
  filter_upwards [raw,all_levels w 16 (fun _ => 1)] with a facts levels
  intro num j k level hw l hl
  obtain ⟨tau,tol,large⟩ := facts
  let r := root8 (a.R j)
  let t := 1+(k:ℝ)
  have rp : 0 ≤ r := by unfold r root8; positivity
  have power : r^8 = a.R j := root8_pow _
  have scale : t^2 ≤ r := by
    apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) rp
    rw [← pow_mul,show 2*8 = 16 from rfl,power]
    have bound : (1+k)^16 ≤ a.R j := by simpa only [one_mul] using levels num j k level
    unfold t
    exact_mod_cast bound
  have one : 1 ≤ r := (one_le_pow₀ (show 1 ≤ t from le_add_of_nonneg_right
    (Nat.cast_nonneg _))).trans scale
  have coeff : 4000*B*a.C ≤ r*(a.pairTol*l) := by
    have c : 4000*B*a.C/(a.pairTol*d) ≤ r :=
      le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) rp
        ((large.trans (radius_ge num j)).trans_eq power.symm)
    exact ((div_le_iff₀ (mul_pos tol hd)).mp c).trans (by gcongr)
  have lp := hd.trans_le hl
  have cost : 4000*B*a.C*t^2*r ≤ (a.R j:ℝ)*(a.pairTol*l) := by
    calc
      _ ≤ r*(a.pairTol*l)*r*r := by gcongr
      _ = r^3*(a.pairTol*l) := by ring
      _ ≤ r^8*(a.pairTol*l) := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ one (by decide)) (mul_pos tol lp).le
      _ = _ := by rw [power]
  have bound : 100*B*size a j ≤ a.pairTol*√a.β*l*width (a.R j) k := by
    have widthBound : (a.R j:ℝ) ≤ 40*t^2*width (a.R j) k := width_lower hw
    apply le_of_mul_le_mul_right _ (show 0 < 40*t^2 by unfold t; positivity)
    change 100*B*(a.C*√a.β*r)*(40*t^2) ≤ _
    linarith only [mul_le_mul_of_nonneg_right cost (sqrt_nonneg a.β),
      mul_le_mul_of_nonneg_left widthBound (show 0 ≤ a.pairTol*√a.β*l by positivity)]
  refine ⟨tau,?_,?_⟩
  · have cp := zero_lt_one.trans_le num.big
    have sn : 0 ≤ size a j := by unfold size; positivity
    have wr : (width (a.R j) k:ℝ) ≤ a.R j := Nat.cast_le.mpr (Nat.div_le_self _ _)
    exact (mul_le_mul_of_nonneg_right (by linarith only [hb] : 10 ≤ 100*B) sn).trans
      (bound.trans (mul_le_mul_of_nonneg_left wr (by positivity)))
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact bound

end Orient.Swap.Str
