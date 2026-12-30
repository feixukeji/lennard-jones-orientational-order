import Order.MeanComparison
import Order.CountMoves

noncomputable section
open LJ Set Filter MeasureTheory
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

def gradientBudget (a : Params) (C : ℝ) :=
  4*(10012+10*Code.threshold a)*527^2 + 4000000*C*(3*31^2)^2

private lemma gradient_arith {C t L w d E : ℝ} {m k n : ℕ}
    (hc : 0 < C) (ht : 10000 ≤ t) (hl : 0 ≤ L) (hw : 0 ≤ w) (hd : 0 ≤ d)
    (pay : (1+L)*(1+(k:ℝ))+w+d ≤ n) (card : m ≤ 527^2*k)
    (near : E ≤ (3*31^2:ℝ)^2*d) :
    4*((m:ℝ)*(12+L+(10000+10*t)) + 1000000*C*E) ≤
      (4*(10012+10*t)*527^2 + 4000000*C*(3*31^2)^2)*n := by
  have ht' : 0 ≤ t := by linarith
  have base : (1+L)*(k:ℝ) ≤ n := by linarith only [pay,hw,hd,hl]
  have dev : d ≤ n := by
    have h : 0 ≤ (1+L)*(1+(k:ℝ)) := by positivity
    linarith only [h,hw,pay]
  have cost : 12+L+(10000+10*t) ≤ (10012+10*t)*(1+L) := by
    linarith only [hl,mul_nonneg ht' hl]
  have size : (m:ℝ) ≤ 527^2*(k:ℝ) := by exact_mod_cast card
  have fixed := mul_le_mul size cost (by positivity) (by positivity)
  have errors := near.trans (mul_le_mul_of_nonneg_left dev (by positivity))
  linarith only [fixed,mul_le_mul_of_nonneg_left base (show 0 ≤ 10012+10*t by positivity),
    mul_le_mul_of_nonneg_left errors hc.le]

theorem gradient_price {r : Run} {j n : ℕ} {p : Period} {X : Cloud} {γ C : ℝ}
    (hc : 0 < C) (R : Ready r j) (hx : r.admissible j p X) (g : 0 < γ) (u : γ < 1)
    (μ : Measure (encode r γ j p X).Space)
    (pay : bill r γ j p X (encode r γ j p X) μ ≤ n) :
    let Y := (encode r γ j p X).placed p (∫ x, x ∂μ)
    (∑ Q ∈ vertices r j p X, 4*(12+Real.log (1/γ)+nodeFee r j p X Y C Q)) ≤
      gradientBudget r.a C*n := by
  intro Y
  let b := encode r γ j p X
  have card : (vertices r j p X).card ≤ 527^2*b.occupied p (r.a.M j) :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans
      ((Finset.card_le_card (leaves_sub hx)).trans (envelope_bound r j p X γ))
  have w : 0 ≤ b.W (failed p (r.spacing j) (r.a.tol j) X) :=
    le_trans (by positivity) (b.W_lower _)
  have d : 0 ≤ deviation p (r.spacing j) r.a.analytic Y :=
    Finset.sum_nonneg fun _ _ => by split <;> positivity
  simp only [nodeFee,← add_assoc (12+Real.log (1/γ)) (10000+10*Code.threshold r.a)]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  exact gradient_arith hc R.threshold (Real.log_nonneg ((one_le_div g).mpr u.le))
    w d pay card (near_sum hx Y)

end Orient.Rec.Fibre
