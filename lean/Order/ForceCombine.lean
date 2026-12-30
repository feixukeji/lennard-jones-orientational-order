import Order.GuardEstimate

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete FinVol Cpl

variable {d : ℕ} {K : Vec d → ℝ} {μ : Measure (Vec d)}

lemma loss_positive {F : Vec d → ℝ} (g : ForceFamily K μ) {loss : Vec d → ℝ}
    (bound : ∀ z v, fderiv ℝ F z v ≤ g.eval z v + g.penalty v/8 + loss z) :
    ∀ z, 0 ≤ loss z := by
  intro z
  simpa [ForceFamily.eval,ForceFamily.penalty] using bound z 0

lemma force_triangle (g h u : ForceFamily K μ) (eq : ∀ v, h.penalty v = g.penalty v)
    (pen : ∀ v, u.penalty v = (g.penalty v+h.penalty v)/2)
    (eval : ∀ z v, u.eval z v = g.eval z v+h.eval z v)
    {F H R : Vec d → ℝ} (df : Differentiable ℝ F) (dh : Differentiable ℝ H)
    (dr : Differentiable ℝ R) {p q r : Vec d → ℝ}
    (bf : ∀ z v, fderiv ℝ F z v ≤ g.eval z v + g.penalty v/8 + p z)
    (bh : ∀ z v, fderiv ℝ H z v ≤ h.eval z v + h.penalty v/8 + q z)
    (br : ∀ z v, -fderiv ℝ R z v ≤ g.penalty v/8 + r z) :
    ∀ z v, fderiv ℝ (fun x => F x + H x - R x) z v ≤
      u.eval z v + u.penalty v/2 + (p z+q z+r z) := by
  intro z v
  rw [fderiv_fun_sub ((df z).fun_add (dh z)) (dr z),fderiv_fun_add (df z) (dh z),
    sub_apply,add_apply,eval,pen]
  have nn : 0 ≤ g.penalty v := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [bf z v,bh z v,br z v,nn,eq v]

lemma force_cost {e f F G x y r s t U V W Q : ℝ}
    (one : e+F+|x| ≤ U) (two : f ≤ V) (three : |y| ≤ W)
    (fr : 0 ≤ F) (pay : G ≤ Q)
    (tail : s+|t| ≤ r) :
    2*(e+f)+(F+G+s)+(x+y-t) ≤ 2*U+2*V+W+Q+r := by
  linarith only [one,two,three,fr,pay,tail,le_abs_self x,le_abs_self y,
    neg_le_abs t,abs_nonneg x]

end Orient.Vib.Pinned
