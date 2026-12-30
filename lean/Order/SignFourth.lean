import Order.TestSigns

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned

variable {n : ℕ}

theorem sign_fourth (x : Fin n → ℝ) :
    (∑ s : Signs n, signDot s x ^ 4) ≤
      3*(Fintype.card (Signs n):ℝ)*(∑ i, x i^2)^2 := by
  have step (i : Fin n) : (∑ s : Signs n, signValue s i * signDot s x) =
      (Fintype.card (Signs n):ℝ)*x i := by
    have e := Equiv.sum_comp (signFlip i) (fun s => signValue s i * signDot s x)
    have flip (s : Signs n) : signValue (signFlip i s) i * signDot (signFlip i s) x =
        2*x i - signValue s i * signDot s x := by
      rw [flip_value,flip_dot]
      linear_combination 2*x i * sign_sq s i
    simp only [flip,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at e
    linarith only [e]
  have cubic (i : Fin n) : (∑ s : Signs n, signValue s i * signDot s x ^ 3) =
      3*x i*(∑ s : Signs n, signDot s x ^ 2) - 2*(Fintype.card (Signs n):ℝ)*x i^3 := by
    have e := Equiv.sum_comp (signFlip i) (fun s => signValue s i * signDot s x ^ 3)
    have flip (s : Signs n) : signValue (signFlip i s) i * signDot (signFlip i s) x ^ 3 =
        6*x i*signDot s x^2 - 12*x i^2*(signValue s i * signDot s x) +
          8*x i^3 - signValue s i * signDot s x ^ 3 := by
      rw [flip_value,flip_dot]
      linear_combination (6*x i*signDot s x^2 - 12*x i^2*signValue s i*signDot s x +
        8*x i^3*(signValue s i^2+1)) * sign_sq s i
    simp only [flip,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,
      nsmul_eq_mul,step] at e
    linarith only [e]
  have each (s : Signs n) : signDot s x ^ 4 =
      ∑ i, (signValue s i * signDot s x ^ 3) * x i := by
    simp_rw [mul_right_comm (signValue s _) (signDot s x ^ 3)]
    rw [← sum_mul,show signDot s x ^ 4 = signDot s x * signDot s x ^ 3 by ring]
    rfl
  simp_rw [each]
  rw [sum_comm]
  calc
    _ ≤ ∑ i, 3*(∑ s : Signs n, signDot s x ^ 2)*x i^2 := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_mul,cubic]
      linarith only [show 0 ≤ (Fintype.card (Signs n):ℝ)*x i^4 by positivity]
    _ = _ := by rw [← mul_sum,sign_second]; ring

end Orient.Vib.Pinned
