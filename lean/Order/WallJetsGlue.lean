import Order.WallJetsBounds

noncomputable section
open Set Filter Real Topology
open scoped Classical ContDiff
namespace Orient.Swap.Jet.WallJets

variable {x : ℝ} {g : ℝ → ℝ}

private lemma glue_derivative (i : ℕ) (g : ℝ → ℝ) :
    Control x (expNegInvGlue ∘ g) (iteratedDeriv i expNegInvGlue ∘ g) := by
  refine ⟨coeffSum (pol i),(pol i).natDegree,Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  refine .of_forall fun y => ?_
  rw [Function.comp_apply,Function.comp_apply,deriv_glue,abs_mul,
    abs_of_nonneg (expNegInvGlue.nonneg _)]
  rcases le_or_gt (g y) 0 with h|h
  · simp [expNegInvGlue.zero_of_nonpos h]
  have b : |(g y)⁻¹| ≤ scale (expNegInvGlue (g y)) := by
    rw [scale,expNegInvGlue,ite_eq_right (not_le.mpr h),log_exp,abs_neg]
    exact le_add_of_nonneg_left zero_le_one
  exact mul_le_mul_of_nonneg_right (poly_le _ b (one_scale _) le_rfl)
    (expNegInvGlue.nonneg _)

private lemma prod_cont {ι : Type} (s : Finset ι) (u : ι → ℝ → ℝ)
    (h : ∀ i, ContinuousAt (u i) x) : ContinuousAt (fun y => ∏ i ∈ s, u i y) x := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact continuousAt_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

-- Every term in the chain rule retains a derivative of the flat outer
-- function. The other factors are continuous at the base point.
lemma glue (hg : ContDiffAt ℝ 9 g x) : Relative x (expNegInvGlue ∘ g) := by
  have smooth : ContDiff ℝ 9 expNegInvGlue := expNegInvGlue.contDiff
  have nn : ∀ᶠ y in 𝓝 x, 0 ≤ (expNegInvGlue ∘ g) y :=
    .of_forall fun _ => expNegInvGlue.nonneg _
  refine ⟨smooth.contDiffAt.comp x hg,nn,fun n hn => ?_⟩
  let term (c : OrderedFinpartition n) (y : ℝ) :=
    iteratedDeriv c.length expNegInvGlue (g y) * ∏ j, iteratedDeriv (c.partSize j) g y
  refine (Control.sum Finset.univ term nn ?_).congr ?_
  · intro c _
    exact (glue_derivative c.length g).mul_cont
      (prod_cont Finset.univ (fun i => iteratedDeriv (c.partSize i) g)
        (fun i => jet_cont hg ((c.partSize_le i).trans hn)))
  filter_upwards [hg.eventually (by norm_num)] with y hy
  exact iteratedDeriv_comp_eq_sum_orderedFinpartition smooth.contDiffAt hy (order_lt hn).le

end Orient.Swap.Jet.WallJets
