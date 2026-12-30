import Order.SmallLists

noncomputable section
open LJ MeasureTheory Real Finset
open scoped Classical
namespace Orient.Vib.Mod
open Concrete Cpl

theorem max_moment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type} (V : Finset ι) (f : ι → Ω → ℝ) {C K r : ℝ} (hc : 0 ≤ C) (hk : 0 ≤ K)
    (hr : 0 < r) (k : ℕ) (card : (V.card:ℝ) ≤ C*4^k)
    (pay : ∀ i ∈ V, Budget P (fun z => (f i z)^32) (K*r^32)) :
    ∃ g, Budget P g ((1+C*K)*r^2*(9/8:ℝ)^k) ∧
      ∀ z, 0 ≤ g z ∧ ∀ i ∈ V, (f i z)^2 ≤ g z := by
  let X := r^2*(9/8:ℝ)^k
  have hx : 0 < X := by unfold X; positivity
  have growth : r^32*4^k ≤ X^16 := by
    unfold X
    rw [mul_pow,← pow_mul,pow_right_comm (9/8:ℝ) k 16]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (4:ℝ) ≤ (9/8:ℝ)^16) k) (by positivity)
  have base : Budget P (fun _ => X) X := ⟨integrable_const _,by simp⟩
  have tail := (Budget.sum (F := fun i z => (f i z)^32) (A := fun _ => K*r^32) pay).mul
    (show 0 ≤ (X^15)⁻¹ by positivity)
  refine ⟨_,(base.add tail).mono ?_,?_⟩
  · rw [sum_const,nsmul_eq_mul,mul_assoc (1+C*K)]
    change X + _ ≤ (1+C*K)*X
    rw [add_mul,one_mul]
    refine add_le_add le_rfl ?_
    rw [inv_mul_le_iff₀ (by positivity)]
    calc
      _ ≤ C*4^k*(K*r^32) := mul_le_mul_of_nonneg_right card (by positivity)
      _ = C*K*(r^32*4^k) := by ring
      _ ≤ C*K*X^16 := mul_le_mul_of_nonneg_left growth (by positivity)
      _ = X^15*(C*K*X) := by ring
  intro z
  have nn : 0 ≤ ∑ i ∈ V, (f i z)^32 := sum_nonneg fun _ _ => by positivity
  have hn := mul_nonneg (inv_nonneg.mpr (pow_nonneg hx.le 15)) nn
  refine ⟨add_nonneg hx.le hn,fun i hi => ?_⟩
  rcases le_total ((f i z)^2) X with small | large
  · exact small.trans (le_add_of_nonneg_right hn)
  refine le_trans ?_ (le_add_of_nonneg_left hx.le)
  rw [le_inv_mul_iff₀ (pow_pos hx 15)]
  calc
    _ ≤ ((f i z)^2)^15 * (f i z)^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le large 15) (sq_nonneg _)
    _ = (f i z)^32 := by rw [← pow_succ,← pow_mul]
    _ ≤ _ := single_le_sum (f := fun j => (f j z)^32) (fun _ _ => by positivity) hi

end Orient.Vib.Mod
