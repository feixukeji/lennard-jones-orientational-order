import Order.ChartSpin

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Pinned

variable {d n : ℕ} {K : Vec d → ℝ} {μ : Measure (Vec d)}

lemma linear_family (E : Vec d ≃ₗ[ℝ] Vec n) (f : Vec d → Vec d →L[ℝ] ℝ)
    (bill : Fin n → ℝ)
    (h : ∀ i, ∃ T : ForceTest K μ (fun z => f z (testDir E i)), T.expense ≤ bill i) :
    ∃ g : ForceFamily K μ, g.expense ≤ ∑ i, bill i ∧
      (∀ v, g.penalty v = ‖E v‖^2) ∧ ∀ z v, g.eval z v = f z v := by
  choose T pay using h
  let g : ForceFamily K μ := ⟨n, testCoord E, fun i z => f z (testDir E i), T⟩
  exact ⟨g, sum_le_sum (fun i _ => pay i), trace_norm E, fun z => trace_expand E (f z)⟩

lemma test_pair_sum {f g : Vec d → ℝ} (hk : SmoothEnergy K)
    (T : ForceTest K μ f) (S : ForceTest K μ g) :
    ∃ U : ForceTest K μ (fun z => f z + g z), U.expense ≤ 2*(T.expense + S.expense) := by
  have cost {u : Vec d → ℝ} (R : ForceTest K μ u) :
      Cpl.Budget μ (fun x => ∑ i, R.coeff i x ^ 2) R.expense :=
    Cpl.Budget.sum (s := univ) (F := fun i x => R.coeff i x ^ 2)
      (A := fun i => ∫ x, R.coeff i x ^ 2 ∂μ) (fun i _ => ⟨R.moment i, le_rfl⟩)
  have fee := ((cost T).add (cost S)).mul (by norm_num : (0:ℝ) ≤ 2)
  refine test_of_gradient hk (T.smooth.add S.smooth) (T.square.add S.square) ?_ fee ?_
  · intro x
    exact mul_nonneg (by norm_num) (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _))
  intro x v
  rw [fderiv_fun_add (T.smooth.differentiable_one x) (S.smooth.differentiable_one x), add_apply]
  refine add_sq_le.trans ?_
  rw [mul_assoc (2:ℝ), add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (T.derivative x v) (S.derivative x v)) (by norm_num)

end Orient.Vib.Pinned
