import Order.TestSigns

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned

variable {n d : ℕ}

lemma sign_cross (x y : Fin n → ℝ) :
    (∑ s : Signs n, signDot s x * signDot s y) =
      (Fintype.card (Signs n):ℝ)*∑ i, x i*y i := by
  have add (s : Signs n) : signDot s (x+y) = signDot s x + signDot s y := by
    simp only [signDot, Pi.add_apply, mul_add, sum_add_distrib]
  have expand (a b : ℝ) : (a+b)^2 = a^2 + 2*(a*b) + b^2 := by ring
  have h := sign_second (x+y)
  simp only [add, Pi.add_apply, expand, sum_add_distrib, ← mul_sum, sign_second] at h
  linarith only [h]

lemma sign_expand (E : Vec d ≃ₗ[ℝ] Vec n) (f : Vec d →L[ℝ] ℝ) (v : Vec d) :
    (∑ s : Signs n, f (signDir E s) * signCoord E s v) =
      (Fintype.card (Signs n):ℝ)*f v := by
  have h := sign_cross (fun i => f (testDir E i)) (fun i => testCoord E i v)
  rw [trace_expand] at h
  simpa only [signDir, signCoord, map_sum, map_smul, _root_.sum_apply, smul_apply,
    smul_eq_mul, signDot] using h

lemma sign_norm (E : Vec d ≃ₗ[ℝ] Vec n) (v : Vec d) :
    (∑ s : Signs n, signCoord E s v ^ 2) =
      (Fintype.card (Signs n):ℝ)*‖E v‖^2 := by
  have h := sign_second (fun i => testCoord E i v)
  rw [trace_norm] at h
  simpa only [signCoord, _root_.sum_apply, smul_apply, smul_eq_mul, signDot] using h

end Orient.Vib.Pinned
