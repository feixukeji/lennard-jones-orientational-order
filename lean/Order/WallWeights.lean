import Order.WallRoots

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

lemma weight_price (w : Window) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ a in table w, 0 < a.b ∧ a.b ≤ 1 ∧ 1 ≤ a.β ∧ ∀ k : ℕ,
      (wallScale a k / spinRate k)^2 * exp (-(c*a.b^2/18432)*a.β*2^k) ≤ 1 := by
  have small : ∀ᶠ a in table w, 0 < a.b ∧ a.b ≤ 1 := by
    apply table_iff.mpr
    refine .of_forall fun _ => .of_forall fun _ => fun _ _ _ _ _ _ => ?_
    filter_upwards [knobs_large (by decide : 9 < 26) 1] with f hf
    exact .of_forall fun _ _ _ =>
      ⟨inv_pos.mpr (zero_lt_one.trans hf),inv_le_one_of_one_le₀ hf.le⟩
  filter_upwards [wall_price_table w (half_pos hc),small] with a price size
  refine ⟨size.1,size.2,price.1,fun k => ?_⟩
  let x := -(c/2*a.b^2/18432)*a.β*2^k
  have bound : exp x * wallScale a k ≤ spinRate k := by
    rw [wallScale,← mul_div_assoc]
    simpa only [x,spinRate,zero_div,add_zero] using price.2.2 0 le_rfl k
  have double : exp (-(c*a.b^2/18432)*a.β*2^k) = (exp x)^2 := by
    rw [pow_two (exp x),← exp_add]
    congr 1
    unfold x
    ring
  rw [double,div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos (spinRate_pos k) 2),
    one_mul,mul_comm,← mul_pow]
  exact pow_le_pow_left₀ (by unfold wallScale; positivity) bound 2

lemma weight_law {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Params} {n k : ℕ} {d : Mod.Test k} {Q : Ω → Patch} {R : Ω → ℝ} {B h : ℝ}
    (hb : 0 ≤ B) (price : (wallScale a k / spinRate k)^2 * h ≤ 1)
    (eq : ∀ z, ‖wallArgument a d (Q z)‖ = R z)
    (bill : Budget μ (fun z => Radial.strength (Radial.join n) (R z)^2) (B*h)) :
    Budget μ (fun z => wallWeight a n d (Q z)) (1+B) := by
  have one : Budget μ (fun _ => (1:ℝ)) 1 := ⟨integrable_const _,by simp⟩
  simp only [wallWeight,eq,mul_pow]
  refine one.add ((bill.mul (sq_nonneg (wallScale a k / spinRate k))).mono ?_)
  rw [mul_left_comm]
  exact mul_le_of_le_one_right hb price

end Orient.Vib.Pinned.Net
