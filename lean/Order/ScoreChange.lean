import Order.ResponseWork
import Order.SpacingCost

noncomputable section
open LJ Real
namespace Orient.Vib.Mod
open Concrete FinVol

theorem score_change {a : Params} {M : ℕ} {x δ A B ε : ℝ} {U W : Correction}
    (hx : x ∈ interval a.w) (hd : 0 ≤ δ) (ha : 0 < A) (hb : 0 ≤ B) (he : 0 < ε)
    (sm : ∀ t ∈ interval a.w, ∀ u, ContDiffAt ℝ 2 (costAt a W M) (t,u))
    (b : ∀ t ∈ interval a.w, ∀ u h v,
      |D₂ (costAt a W M) (t,u) (h,v) (h,v)| ≤ A*(h^2*massScale u+edges v))
    (same : ∀ u, |fderiv ℝ (costAt a U M) (x,u) (1,0) - fderiv ℝ (costAt a W M) (x,u) (1,0)| ≤
      B*δ*massScale u)
    (t : ℝ) (ht : δ < t) (u v : Field M) :
    t * |fderiv ℝ (costAt a W M) (x,v) (1,0) - fderiv ℝ (costAt a U M) (x,u) (1,0)| ≤
      (2*(A+A^2/ε)+B)*t^2*(massScale u+massScale v) + ε*edges (v-u) := by
  have tp := hd.trans_lt ht
  have m := massScale_nn u
  have n := massScale_nn v
  have d := score_work (J := interval a.w) (convex_Ioo _ _) (costAt a W M)
    ha sm b hx hx u v he t (by simpa)
  have q := same u
  rw [abs_sub_comm] at q
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (fderiv ℝ (costAt a W M) (x,u) (1,0)) _)
    tp.le).trans ?_
  rw [mul_add]
  refine (add_le_add d (mul_le_mul_of_nonneg_left q tp.le)).trans ?_
  change 2*(A+A^2/ε)*t^2*(massScale u+massScale v) + ε*edges (v-u) +
    t*(B*δ*massScale u) ≤ _
  linarith only [mul_le_mul_of_nonneg_left ht.le (show 0 ≤ t*B*massScale u by positivity),
    show 0 ≤ B*t^2*massScale v by positivity]

end Orient.Vib.Mod
