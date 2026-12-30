import Order.SignedTrace

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned

variable {n d : ℕ} {K f : Vec d → ℝ} {μ : Measure (Vec d)}

lemma scale_test (T : ForceTest K μ f) {b : ℝ} (hb : 0 ≤ b) :
    ∃ S : ForceTest K μ (fun x => b*f x), S.expense = b^2*T.expense := by
  let S : ForceTest K μ (fun x => b*f x) :=
    { size := T.size
      coeff := fun i x => b*T.coeff i x
      test := T.test
      smooth := contDiff_const.mul T.smooth
      square := T.square.const_mul _
      moment := fun i => by
        simp only [mul_pow]
        exact (T.moment i).const_mul _
      deriv := by
        intro x v
        rw [fderiv_const_mul (T.smooth.differentiable_one x),smul_apply,smul_eq_mul,
          abs_mul,abs_of_nonneg hb]
        simpa only [mul_sum,mul_assoc] using mul_le_mul_of_nonneg_left (T.deriv x v) hb
      dual := T.dual }
  exact ⟨S,by simp only [ForceTest.expense,S,mul_pow,integral_const_mul,mul_sum]⟩

lemma signed_family (E : Vec d ≃ₗ[ℝ] Vec n) (F : Vec d → Vec d →L[ℝ] ℝ)
    (bill : Signs n → ℝ)
    (test : ∀ s, ∃ T : ForceTest K μ (fun x => F x (signDir E s)), T.expense ≤ bill s) :
    ∃ g : ForceFamily K μ, g.expense ≤ (∑ s, bill s)/(Fintype.card (Signs n):ℝ) ∧
      (∀ v, g.penalty v = ‖E v‖^2) ∧ ∀ z v, g.eval z v = F z v := by
  let N := Fintype.card (Signs n)
  have np : 0 < (N:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let σ := (√(N:ℝ))⁻¹
  have sq : σ^2 = (N:ℝ)⁻¹ := by unfold σ; rw [inv_pow,sq_sqrt np.le]
  let e : Fin N ≃ Signs n := (Fintype.equivFin _).symm
  have scaled (s) : ∃ T : ForceTest K μ (fun x => σ*F x (signDir E s)),
      T.expense ≤ (N:ℝ)⁻¹*bill s := by
    obtain ⟨T,h⟩ := test s
    obtain ⟨U,eq⟩ := scale_test T (by unfold σ; positivity : 0 ≤ σ)
    exact ⟨U,eq.trans_le (by rw [sq]; exact mul_le_mul_of_nonneg_left h (by positivity))⟩
  choose T fee using scaled
  let g : ForceFamily K μ :=
    { n := N
      direction := fun i => σ • signCoord E (e i)
      component := fun i x => σ*F x (signDir E (e i))
      tests := fun i => T (e i) }
  refine ⟨g,?_,fun v => ?_,fun x v => ?_⟩
  · change (∑ i, (T (e i)).expense) ≤ (∑ s, bill s)/(N:ℝ)
    rw [Equiv.sum_comp e (fun s => (T s).expense),div_eq_inv_mul,mul_sum]
    exact sum_le_sum fun s _ => fee s
  · simp only [ForceFamily.penalty,g,smul_apply,smul_eq_mul,mul_pow,sq,← mul_sum]
    rw [Equiv.sum_comp e (fun s => signCoord E s v ^ 2),sign_norm,inv_mul_cancel_left₀ np.ne']
  have scale (a b : ℝ) : σ*a*(σ*b) = (N:ℝ)⁻¹*(a*b) := by rw [mul_mul_mul_comm,← sq, pow_two]
  simp only [ForceFamily.eval,g,smul_apply,smul_eq_mul,scale,← mul_sum]
  rw [Equiv.sum_comp e (fun s => F x (signDir E s) * signCoord E s v),
    sign_expand,inv_mul_cancel_left₀ np.ne']

end Orient.Vib.Pinned
