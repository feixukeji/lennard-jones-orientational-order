import Order.WallMotion

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned

variable {d : ℕ} {K f : Vec d → ℝ} {μ : Measure (Vec d)}

lemma rescale_test (T : ForceTest K μ f) :
    ∃ U : ForceTest K μ (fun z => √2*f z), U.expense = 2*T.expense := by
  have sq : (√2)^2 = 2 := Real.sq_sqrt (by norm_num)
  let U : ForceTest K μ (fun z => √2*f z) :=
    { size := T.size
      coeff := fun i x => √2*T.coeff i x
      test := T.test
      smooth := contDiff_const.mul T.smooth
      square := T.square.const_mul _
      moment := fun i => by
        simp only [mul_pow,sq]
        exact (T.moment i).const_mul _
      deriv := by
        intro x v
        rw [fderiv_const_mul (T.smooth.differentiable_one x),smul_apply,smul_eq_mul,
          abs_mul,abs_of_nonneg (sqrt_nonneg _)]
        simpa only [mul_sum,mul_assoc] using
          mul_le_mul_of_nonneg_left (T.deriv x v) (sqrt_nonneg 2)
      dual := T.dual }
  refine ⟨U,?_⟩
  simp only [ForceTest.expense,U,mul_pow,sq,integral_const_mul,mul_sum]

lemma join_forces (g h : ForceFamily K μ) :
    ∃ u : ForceFamily K μ, u.expense = 2*(g.expense+h.expense) ∧
      (∀ z, u.penalty z = (g.penalty z+h.penalty z)/2) ∧
      ∀ x z, u.eval x z = g.eval x z + h.eval x z := by
  let e : Fin (g.n+h.n) ≃ Fin g.n ⊕ Fin h.n := finSumFinEquiv.symm
  let D := Sum.elim g.direction h.direction
  let F := Sum.elim g.component h.component
  let cost := Sum.elim (fun i => (g.tests i).expense) (fun i => (h.tests i).expense)
  have scaled (i : Fin g.n ⊕ Fin h.n) :
      ∃ U : ForceTest K μ (fun z => √2*F i z), U.expense = 2*cost i := by
    cases i with
    | inl i => exact rescale_test (g.tests i)
    | inr i => exact rescale_test (h.tests i)
  choose U pay using scaled
  let u : ForceFamily K μ :=
    { n := g.n+h.n
      direction := fun i => (√2)⁻¹ • D (e i)
      component := fun i x => √2*F (e i) x
      tests := fun i => U (e i) }
  refine ⟨u,?_,fun z => ?_,fun x z => ?_⟩
  · rw [ForceFamily.expense,← Equiv.sum_comp e.symm,Fintype.sum_sum_type]
    simp only [u,Equiv.apply_symm_apply,pay,cost,Sum.elim_inl,Sum.elim_inr,
      ForceFamily.expense,mul_add,mul_sum]
  · rw [ForceFamily.penalty,← Equiv.sum_comp e.symm,Fintype.sum_sum_type]
    simp only [u,Equiv.apply_symm_apply,D,Sum.elim_inl,Sum.elim_inr,smul_apply,smul_eq_mul,
      mul_pow,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),← mul_sum,ForceFamily.penalty]
    ring
  · have cancel (a b : ℝ) : √2*a*((√2)⁻¹*b) = a*b := by
      rw [mul_mul_mul_comm,mul_inv_cancel₀ (by positivity : √2 ≠ 0),one_mul]
    rw [ForceFamily.eval,← Equiv.sum_comp e.symm,Fintype.sum_sum_type]
    simp only [u,Equiv.apply_symm_apply,F,D,Sum.elim_inl,Sum.elim_inr,smul_apply,smul_eq_mul,
      cancel,ForceFamily.eval]

end Orient.Vib.Pinned
