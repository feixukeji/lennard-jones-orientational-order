import Order.ModelSupport
import Order.ScoreBudget
import Order.ResponseWork

noncomputable section
open LJ Real
namespace Orient.Vib.Mod
open Concrete FinVol Cpl

theorem transfer_work {a : Params} {M k n : ℕ} {x y c C δ B A H : ℝ} {U W : Correction}
    (p : Valid a U x c C M) (q : Valid a W y c C M) (hm : 0 < M)
    (sx : ∀ u, ContDiffAt ℝ 2 (costAt a U M) (x,u))
    (sy : ∀ u, ContDiffAt ℝ 2 (costAt a W M) (y,u))
    (one : ∀ z, (model a M U k n x).score z =
      -fderiv ℝ (costAt a U M) (x,(pack M).symm z) (1,0))
    (two : ∀ z, (model a M W k n y).score z =
      -fderiv ℝ (costAt a W M) (y,(pack M).symm z) (1,0))
    (ha : 0 ≤ A) (hh : 0 ≤ H) (budget : (A+H)*(1+6/c) ≤ B)
    (score : ∀ t, δ < t → ∀ u v,
      t * |fderiv ℝ (costAt a W M) (y,v) (1,0) - fderiv ℝ (costAt a U M) (x,u) (1,0)| ≤
        A*t^2*(massScale u+massScale v) + (c/4)*edges (v-u))
    (force : ∀ t, δ < t → ∀ u v,
      |fderiv ℝ (costAt a U M) (x,u) (0,v) - fderiv ℝ (costAt a W M) (y,u) (0,v)| ≤
        H*t^2*massScale u + (c/4)*edges v) :
    (model a M U k n x).Transfer (model a M W k n y) δ (B*sites M) := by
  intro t ht
  let cost := fun z : Vec (dim M) => (A+H)*massScale ((pack M).symm z)
  have bd : (A+H)*((1+6/c)*sites M) ≤ B*sites M := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right budget (sq_nonneg _)
  refine ⟨cost, cost, ((p.model_budget hm k n).mul (add_nonneg ha hh)).mono bd,
    ((q.model_budget hm k n).mul (add_nonneg ha hh)).mono bd, ?_⟩
  intro z w
  have grad := model_force p q hm sx sy k n z (w-z)
  dsimp only at grad
  rw [map_sub (pack M).symm] at grad
  have work := (le_abs_self _).trans
    (force t ht ((pack M).symm z) ((pack M).symm w - (pack M).symm z))
  rw [← grad] at work
  have lower := model_lower q hm k n z w
  dsimp only at lower
  have extra := mul_nonneg (mul_nonneg hh (sq_nonneg t)) (massScale_nn ((pack M).symm w))
  unfold cost
  rw [one, two, neg_sub_neg]
  linarith only [score t ht ((pack M).symm z) ((pack M).symm w), work, lower, extra]

end Orient.Vib.Mod
