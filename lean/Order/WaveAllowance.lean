import Order.ChartPairs

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Pinned
open Concrete

variable {G L : Lattice → ℝ} {m n l s : ℝ}

def modeSum (m n l s : ℝ) (G L : Lattice → ℝ) :=
  ∑ h ∈ range (2*⌈2*s⌉₊+1), ∑ j ∈ range h,
    let v := side h j
    if ‖pt v‖ ≤ s then wave m n l ‖pt v‖ (L v) (G v) else 0

theorem mode_bound (hn : 6 ≤ n) (hm : n < m) (hl : 0 < l) (hl' : l ≤ 1) (hs : 1 ≤ s)
    (nn : ∀ v, 0 ≤ G v)
    (polar : ∀ v, 0 < ‖pt v‖ → ‖pt v‖ ≤ s → G v ≤ 4*L v ∧ 4*L v ≤ 3*G v)
    (paths : ∀ h < 2*⌈2*s⌉₊+1, ∀ j < h, G (side h j) ≤ (h:ℝ)^2*G e) :
    factor m n l/200 * G e ≤ modeSum m n l s G L ∧
      modeSum m n l s G L ≤ 2*(factor m n l*(m+2)/(m-n))*G e := by
  let N := 2*⌈2*s⌉₊+1
  have hN : 3 ≤ N := by
    have : 1 ≤ ⌈2*s⌉₊ := by
      exact_mod_cast (show (1:ℝ) ≤ ⌈2*s⌉₊ by linarith [Nat.le_ceil (2*s)])
    unfold N
    omega
  let T (h j : ℕ) := if ‖pt (side h j)‖ ≤ s then
    wave m n l ‖pt (side h j)‖ (L (side h j)) (G (side h j)) else 0
  have split_sum : modeSum m n l s G L =
      wave m n l 1 (L e) (G e) + ∑ h ∈ Ico 2 N, ∑ j ∈ range h, T h j := by
    change (∑ h ∈ range N, ∑ j ∈ range h, T h j) = _
    rw [← sum_range_add_sum_Ico _ (by omega : 2 ≤ N),sum_range_succ _ 1,
      sum_range_one,sum_range_zero,zero_add,sum_range_one]
    simp only [T,show side 1 0 = e by decide,norm_e,ite_eq_left hs]
  let c := factor m n l*G e/4
  let C := factor m n l*(m+2)/(m-n)*G e
  have hf := factor_pos hn hm hl
  have hp : 0 < factor m n l*(m+2)/(m-n) :=
    div_pos (mul_pos hf (by linarith)) (sub_pos.mpr hm)
  have hc : 0 ≤ c := div_nonneg (mul_nonneg hf.le (nn e)) (by norm_num)
  have hC : 0 ≤ C := mul_nonneg hp.le (nn e)
  have far (h) (hh : h ∈ Ico 2 N) (j) (hj : j ∈ range h) :
      -c*tax h j ≤ T h j ∧ T h j ≤ C*tax h j := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp hh
    have ht := tax_nn lo j
    unfold T
    split
    case isFalse =>
      exact ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) ht,mul_nonneg hC ht⟩
    next inside =>
      have w := far_side lo j
      have r : 1 ≤ ‖pt (side h j)‖ := by nlinarith [norm_nonneg (pt (side h j))]
      have hr := zero_lt_one.trans_le r
      obtain ⟨a,b⟩ := polar _ hr inside
      have d := coeff_ge w
      have cost : lossCoeff ‖pt (side h j)‖ * G (side h j) ≤ tax h j * G e := by
        rw [tax,mul_assoc]
        exact mul_le_mul_of_nonneg_left (paths h hi j (mem_range.mp hj))
          (le_trans (by positivity) d)
      constructor
      · refine le_trans ?_ (wave_far hn hm hl hl' hr w (nn _) a b)
        unfold c
        linarith only [mul_le_mul_of_nonneg_left cost hf.le]
      · refine (wave_upper hn hm hl r (nn _) a b).trans ?_
        unfold C
        rw [mul_assoc _ (G e),mul_comm (G e)]
        apply mul_le_mul_of_nonneg_left _ hp.le
        rw [div_eq_inv_mul,← one_div]
        exact (mul_le_mul_of_nonneg_right d (nn _)).trans cost
  have tail : -c*(49/50) ≤ ∑ h ∈ Ico 2 N, ∑ j ∈ range h, T h j := by
    refine (mul_le_mul_of_nonpos_left (tax_bound hN) (neg_nonpos.mpr hc)).trans ?_
    simp only [mul_sum]
    exact sum_le_sum fun h hh => sum_le_sum fun j hj => (far h hh j hj).1
  have top : (∑ h ∈ Ico 2 N, ∑ j ∈ range h, T h j) ≤ C*(49/50) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (tax_bound hN) hC)
    simp only [mul_sum]
    exact sum_le_sum fun h hh => sum_le_sum fun j hj => (far h hh j hj).2
  obtain ⟨a,b⟩ := polar e (by simp) (by simpa using hs)
  have low : c ≤ wave m n l 1 (L e) (G e) := wave_near hn hm hl hl' (nn e) a
  have high : wave m n l 1 (L e) (G e) ≤ C := by
    simpa only [one_pow,div_one,C] using wave_upper hn hm hl le_rfl (nn e) a b
  rw [split_sum]
  unfold c at low tail
  unfold C at high top hC
  constructor
  · linarith only [low,tail]
  · linarith only [high,top,hC]

end Orient.Vib.Pinned
