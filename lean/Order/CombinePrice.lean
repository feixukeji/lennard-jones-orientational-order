import Order.WallCharge
import Order.FrameBudget

noncomputable section
open LJ Real Finset MeasureTheory
namespace Orient.Vib.Block
open Cpl

theorem charge_budget {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K W C : ℝ} {n M : ℕ} (hk : 0 < K) (hw : 0 < W) (hc : 0 ≤ C)
    (le : n ≤ M^2) {f : Ω → ℝ} (b : Budget μ f (((n*2:ℕ):ℝ)*K)) :
    Budget μ (fun z => W*((1+C)*(n*2:ℕ)+f z)) ((2*W*(1+C+K))*M^2) := by
  let base := (1+C)*((n*2:ℕ):ℝ)
  have fixed : Budget μ (fun _ => base) base := ⟨integrable_const _,by simp⟩
  refine ((fixed.add b).mul hw.le).mono ?_
  have size : (n:ℝ) ≤ (M:ℝ)^2 := by exact_mod_cast le
  unfold base
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ 2*W*(1+C+K)))
  exact le_of_eq (by ring)

theorem cut_bound {N j M : ℕ} {P L K A Q d w : ℝ}
    (ha : 0 < A) (eq : K = 2048*2^j/M)
    (u F X Y : Fin N → ℝ)
    (pair : Q ≤ d + 4*P*(2*K)^2*normSq u + K^2*L*(∑ i, F i*(u i)^2))
    (wall : 0 ≤ w + (64*K^2)*(∑ i, 90720*(X i + Y i)*(u i)^2)) :
    A*Q ≤ A*(d+w) + (4^j/(M:ℝ)^2) * ∑ i,
      (A*2048^2*(16*P + L*F i + 64*90720*(X i+Y i)))*(u i)^2 := by
  have scale : K^2 = 2048^2 * (4^j/(M:ℝ)^2) := by
    rw [eq,div_pow,mul_pow,pow_right_comm (2:ℝ) j 2,show (2:ℝ)^2 = 4 by norm_num,
      mul_div_assoc]
  have expand : (∑ i, (A*2048^2*(16*P + L*F i + 64*90720*(X i+Y i)))*(u i)^2) =
      A*2048^2*(16*P*normSq u + L*(∑ i, F i*(u i)^2) +
        64*(∑ i, 90720*(X i+Y i)*(u i)^2)) := by
    simp only [normSq,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [expand]
  rw [mul_pow,scale] at pair
  rw [scale] at wall
  linarith only [mul_le_mul_of_nonneg_left pair ha.le,mul_nonneg ha.le wall]

end Orient.Vib.Block
