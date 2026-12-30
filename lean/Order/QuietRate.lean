import Order.RateMixed
import Orient.Swap.Str.Trigger

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Swap.Str
open Concrete

theorem quiet_rate {a : Params} {U : Correction} {i : ℕ} {p : Period}
    {X : Cloud} {z : Plane} (ts : TestScale a) (hr : 1 ≤ (a.R i:ℝ))
    (zero : ∀ x ∈ X, x.2 = ∅)
    (off : ∀ x ∈ X, Close p z (reach a i) x.1 →
      trigger a ((run a U).spacing i) i (support p X) x = 0) :
    intensity a U i p X z = 0 := by
  have keep : keepBits (a.topBit i) X = X := by
    unfold keepBits
    refine Eq.trans (image_congr ?_) image_id
    exact fun x hx => Prod.ext rfl
      (show x.2.filter (· ≤ a.topBit i) = x.2 by simp [zero x hx])
  have rp := zero_lt_one.trans_le hr
  have cp := mul_pos ts.cz.1 rp
  have quiet (t : Plane) (active : cap (a.cz*a.R i) ‖z-t‖ ≠ 0) (x) (hx : x ∈ X) :
      1-cap (a.cz*a.R i) ‖liftAt p z x.1-t‖ *
        trigger a ((run a U).spacing i) i (support p X) x = 1 := by
    by_cases hit : cap (a.cz*a.R i) ‖liftAt p z x.1-t‖ = 0
    · rw [hit, zero_mul, sub_zero]
    have near : Close p z (reach a i) x.1 := by
      apply close_lift
      refine (norm_sub_le_norm_sub_add_norm_sub _ t _).trans ?_
      rw [norm_sub_rev t, reach]
      linarith only [cap_support cp active, cap_support cp hit, rp,
        mul_le_of_le_one_left rp.le ts.cz.2, le_mul_of_one_le_left rp.le (K_large a)]
    rw [off x hx near, mul_zero, sub_zero]
  have prelim_zero : prelim a (run a U).spacing i p z X = 0 := by
    rw [prelim, keep, total]
    refine sum_eq_zero fun A hA => ?_
    have eq := sdiff_union_of_subset (mem_powerset.mp hA)
    have d (f : labels a i (X \ A)) :
        detect a i ((run a U).spacing i) p (z,X \ A,f) (X \ A ∪ A) = 0 := by
      rw [eq]
      unfold detect
      dsimp only
      by_cases active : cap (a.cz*a.R i) ‖z-centre (a.R i) p (z,X \ A,f)‖ = 0
      · rw [active, mul_zero, zero_mul]
      rw [prod_eq_one (quiet _ active), sub_self, mul_zero]
    simp only [weight, ↓reduceIte, d, mul_zero, tsum_zero, max_self]
  simp only [intensity, prelim_zero, mul_zero, zero_div]

end Orient.Swap.Str
