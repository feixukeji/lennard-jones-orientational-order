import Order.TestWeights

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete

lemma signed_weight {ι : Type} [Fintype ι] (f : ι → ℝ)
    (h : (∑ i, exp (-f i)) ≤ 1/8)
    (cost : Option (ι × Fin 2 × Bool) → ℝ)
    (base : cost none = 2) (read : ∀ d, cost (some d) = f d.1) :
    ∑ i, exp (-cost i) ≤ 1 := by
  have p : exp (-2) ≤ 1/2 := by
    rw [exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (2:ℝ)])
  rw [Fintype.sum_option,base,Fintype.sum_prod_type]
  simp only [read,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,nsmul_eq_mul,← mul_sum]
  push_cast
  linarith only [h,p]

end Orient.Rec
