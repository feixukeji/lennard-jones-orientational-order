import Order.MotionPressure

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Pinned

lemma motion_series {B : ℝ} (hb : 5 ≤ B) (m : ℕ) :
    ∃ K > 0, ∀ n : ℕ, (∑ k ∈ range n, (4/63:ℝ)^k *
      (listLog (B*2^k))^m * (1+8*(B*2^k))^3) ≤ K := by
  have bp : 0 < B := by linarith only [hb]
  let term (k : ℕ) := ((k:ℝ)+1)^m * (32/63:ℝ)^k
  have nn (k) : 0 ≤ term k := by unfold term; positivity
  have summable : Summable term := by
    have h := summable_pow_mul_geometric_of_norm_lt_one m (by norm_num : ‖(32/63:ℝ)‖ < 1)
    convert (h.comp_injective (i := fun k : ℕ => k+1)
      (fun _ _ e => Nat.add_right_cancel e)).mul_left (63/32:ℝ) using 1
    ext k
    simp only [term,Function.comp_apply,Nat.cast_add,Nat.cast_one,pow_succ]
    ring
  have pos := summable.tsum_pos nn 0 (by simp [term])
  refine ⟨(1+4*B)^m*(1+8*B)^3 * ∑' k, term k,by positivity,fun n => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (summable.sum_le_tsum (range n) (fun k _ => nn k)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  have size : 1+8*(B*2^k) ≤ (1+8*B)*2^k := by
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)]
  have lp := zero_le_one.trans (listLog_ge (by positivity : 0 ≤ B*2^k))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lp (dyadic_log hb k) m)
    (by positivity : 0 ≤ (4/63:ℝ)^k)) (pow_le_pow_left₀ (by positivity) size 3)
    (by positivity) (by positivity)).trans_eq ?_
  unfold term
  rw [mul_pow (1+4*B),mul_pow (1+8*B),pow_right_comm (2:ℝ) k 3,
    show (32/63:ℝ) = 4/63*2^3 by norm_num,mul_pow (4/63:ℝ)]
  ring

end Orient.Vib.Pinned
