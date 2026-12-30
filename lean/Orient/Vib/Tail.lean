import Orient.Vib.Radial
import Orient.Vib.Orbit

/-! An explicit, exponent-independent tail estimate. The first shell has
unit credit. The second shell uses both radii, √3 and 2, separately. -/
noncomputable section
open Real Finset
namespace Orient.Vib

def tax (h j : ℕ) := lossCoeff ‖pt (side h j)‖ * (h:ℝ)^2

lemma coeff_ge {r : ℝ} (h : 3 ≤ r^2) : 1/r^8 ≤ lossCoeff r := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [log_lower h]

lemma tax_nn {h : ℕ} (hh : 2 ≤ h) (j : ℕ) : 0 ≤ tax h j :=
  mul_nonneg (le_trans (by positivity) (coeff_ge (far_side hh j))) (sq_nonneg _)

lemma tax_two : (∑ j ∈ range 2, tax 2 j) ≤ 57/100 := by
  have a : ‖pt (side 2 0)‖ = 2 := by
    apply (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp
    norm_num [side_sq]
  have b : ‖pt (side 2 1)‖^2 = 3 := by norm_num [side_sq]
  have d := Real.log_pow ‖pt (side 2 1)‖ 2
  rw [b] at d
  push_cast at d
  rw [sum_range_succ,sum_range_one]
  simp only [tax,lossCoeff,a,show ‖pt (side 2 1)‖^8 = 3^4 by rw [← b,← pow_mul]]
  push_cast
  linarith [log_two_lt_d9,log_three_lt_d9]

private lemma loss_large {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (h : 3*t^2 ≤ 4*r^2) :
    lossCoeff r * t^2 ≤ 19/t^5 := by
  have log := Real.log_le_sub_one_of_pos (show 0 < r/3 by positivity)
  rw [Real.log_div hr.ne' (by norm_num)] at log
  have b : 20*Real.log r - 3 ≤ (20/3)*r := by linarith [log_three_lt_d9]
  have a : 6*t ≤ 7*r := by nlinarith
  have w := pow_le_pow_left₀ (by positivity) h 3
  have z := mul_le_mul w a (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right b
    (show 0 ≤ r^8 by positivity)) (sq_nonneg t)).trans ?_
  calc (20/3*r/r^8)*t^2 = 20*t^2/(3*r^7) := by field_simp
       _ ≤ 19/t^5 := by
         rw [div_le_div_iff₀ (by positivity) (by positivity)]
         linarith [show 0 ≤ r^7 by positivity]

private def reserve (x : ℝ) := 19/(3*(x-1/2)^3)

private lemma telescope {x : ℝ} (hx : 3 ≤ x) :
    19/x^4 ≤ reserve x - reserve (x+1) := by
  have ha : 0 < x-1/2 := by linarith
  have hb : 0 < x+1-1/2 := by linarith
  have hc : 0 < x := by linarith
  have c := pow_le_pow_left₀ (mul_pos ha hb).le
    (show (x-1/2)*(x+1-1/2) ≤ x^2 by nlinarith) 3
  unfold reserve
  have he : 0 < x*2-1 := by linarith
  have hf : 0 < 2*(x+1)-1 := by linarith
  field_simp
  try field_simp
  linarith [sq_nonneg (x^2)]

lemma tax_step {h : ℕ} (hh : 3 ≤ h) :
    ∑ j ∈ range h, tax h j ≤ reserve h - reserve (h+1) := by
  have x : (3:ℝ) ≤ h := by exact_mod_cast hh
  have p : (0:ℝ) < h := by linarith
  refine le_trans (b := ∑ _j ∈ range h, (19:ℝ)/(h:ℝ)^5) ?_ ?_
  · apply sum_le_sum
    intro j _
    have a := side_lower h j
    have b : 0 < ‖pt (side h j)‖ := by nlinarith [norm_nonneg (pt (side h j))]
    exact loss_large b p a
  · rw [sum_const,card_range,nsmul_eq_mul,show (h:ℝ)*(19/(h:ℝ)^5) = 19/(h:ℝ)^4 by field_simp]
    exact telescope x

theorem tax_bound {N : ℕ} (hn : 3 ≤ N) :
    ∑ h ∈ Ico 2 N, ∑ j ∈ range h, tax h j ≤ 49/50 := by
  have w : (∑ h ∈ Ico 3 N, ∑ j ∈ range h, tax h j) ≤
      ∑ h ∈ Ico 3 N, (reserve h - reserve (↑(h+1:ℕ))) := by
    apply sum_le_sum
    intro h hh
    push_cast
    exact tax_step (mem_Ico.mp hh).1
  have a := sum_Ico_sub (fun h => -reserve h) hn
  simp only [neg_sub_neg] at a
  rw [a,sum_Ico_eq_sub _ hn, sum_range_succ _ 2] at w
  rw [sum_Ico_eq_sub _ (show 2 ≤ N by omega)]
  have p : 0 ≤ reserve N := by
    have : (3:ℝ) ≤ N := by exact_mod_cast hn
    unfold reserve
    have : 0 < (N:ℝ)-1/2 := by linarith
    positivity
  have q : reserve (↑(3:ℕ)) ≤ 41/100 := by norm_num [reserve]
  linarith! [tax_two]

end Orient.Vib
