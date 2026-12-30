import Order.ShellWork
import Order.PartnerMoment

noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l c C d t T K : ℝ} {a : Params}

def jumpBill (K T : ℝ) (n : ℕ) (S : ℕ → Shell b) (u : b.Space) :=
  ∑ k ∈ range n, K/(T*2^k)^8 * jumpSize (S k) u

lemma jumpBill_nn (hk : 0 < K) (T : ℝ) (n : ℕ) (S : ℕ → Shell b) (u : b.Space) :
    0 ≤ jumpBill K T n S u := sum_nonneg fun _ _ =>
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

lemma jump_sum_cost (ht : 1 ≤ T) {X : ℝ} (hx : 0 ≤ X) (n : ℕ) :
    (∑ k ∈ range n, X/(T*2^k)^2) ≤ 2*X := by
  have g : ∑ k ∈ range n, (1/4:ℝ)^k ≤ 2 := by
    linarith only [geom_sum_mul (1/4:ℝ) n,show 0 ≤ (1/4:ℝ)^n by positivity]
  rw [mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g hx)
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_pow,pow_right_comm (2:ℝ),show (2:ℝ)^2 = 4 by norm_num,one_div,inv_pow,
    ← div_div,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (div_le_self hx (one_le_pow₀ ht)) (by positivity)

lemma jump_rate (hk : 0 < K) (ht : 1 ≤ T) {A X : ℝ} (n : ℕ)
    (ha : 0 ≤ A) (hx : 0 ≤ X) :
    (∑ k ∈ range n, K/(T*2^k)^8*(4*(A*(T*2^k)^3)*(X*(T*2^k)^3))) ≤
      8*K*A*X := by
  have tp := zero_lt_one.trans_le ht
  refine le_trans (le_of_eq ?_) ((jump_sum_cost ht
    (by positivity : 0 ≤ 4*K*A*X) n).trans_eq (by ring))
  exact sum_congr rfl fun _ _ => by field_simp

end Orient.Vib.Pinned
