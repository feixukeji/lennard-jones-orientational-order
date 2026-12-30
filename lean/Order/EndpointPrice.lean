import Order.MiddleIndex

noncomputable section
open LJ Real Filter
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def endTolerance (R : ℕ) := 1/(R:ℝ)^15

private lemma endpoint_count {a : Params} {j : ℕ} (hr : 1 ≤ (a.R j:ℝ)) :
    ((indices a j).length:ℝ) ≤ 600000*(a.R j:ℝ)^3 := by
  have len : ((indices a j).length:ℝ) = (middleIndex a j).card := by
    simpa only [Finset.sum_const, Finset.card_univ, Index, Fintype.card_fin, nsmul_eq_mul,
      mul_one] using middle_index a j (fun _ => 1)
  have levels := (bit_count hr).1.trans (bit_count hr).2
  have tests : Fintype.card (Σ k : Fin (a.topBit j+1), Vib.Mod.Test k.val) ≤ a.R j * 60 := by
    rw [Fintype.card_sigma]
    refine (Finset.sum_le_sum fun k _ => Vib.Mod.test_count k.val).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_le_mul_right 60 levels
  have count : (middleIndex a j).card ≤ 600000*(a.R j)^3 := by
    refine (Finset.card_le_univ _).trans ?_
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ tests).trans_eq (by unfold Params.M; ring)
  rw [len]
  exact_mod_cast count

theorem endpoint_price (w : Window) : ∀ᶠ a in table w, Numeric a → ∀ j,
    let R := a.R j
    2*endTolerance R ≤ 1/(R:ℝ) ∧
    (indices a j).length * endpointCost (1/(R:ℝ)) (endTolerance R) ≤ 1 := by
  filter_upwards [refill_scale w] with a scale
  intro num j R
  have big : (10:ℝ)^10 ≤ R := scale.large.trans (radius_ge num j)
  have hr : 1 ≤ (R:ℝ) := by linarith only [big]
  have pos := zero_lt_one.trans_le hr
  constructor
  · have h : 2 ≤ (R:ℝ)^14 := (by linarith only [big] : 2 ≤ (R:ℝ)).trans
      (le_self_pow₀ hr (by decide))
    unfold endTolerance
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) pos, one_mul, pow_succ]
    exact mul_le_mul_of_nonneg_right h pos.le
  have cost : endpointCost (1/(R:ℝ)) (endTolerance R) = 1024/(R:ℝ)^6 := by
    unfold endpointCost endTolerance
    field_simp
    norm_num
  rw [cost]
  calc
    _ ≤ 600000*(R:ℝ)^3*(1024/(R:ℝ)^6) :=
      mul_le_mul_of_nonneg_right (endpoint_count (a := a) (j := j) hr) (by positivity)
    _ = 614400000/(R:ℝ)^3 := by field_simp; norm_num
    _ ≤ 1 := (div_le_one (by positivity)).mpr
      ((by linarith only [big] : 614400000 ≤ (R:ℝ)).trans (le_self_pow₀ hr (by decide)))

end Orient.Swap.Str
