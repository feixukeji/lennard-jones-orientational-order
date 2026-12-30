import Order.ModelSupport
import Order.ScoreBudget

noncomputable section
open LJ Real
namespace Orient.Vib.Mod
open Concrete FinVol Cpl

theorem model_remainder {a : Params} {M k n : ℕ} {x y c C B A : ℝ} {U : Correction}
    (p : Valid a U x c C M) (q : Valid a U y c C M) (hm : 0 < M)
    (hx : x ∈ interval a.w) (hy : y ∈ interval a.w)
    (one : ∀ z, (model a M U k n x).score z =
      -fderiv ℝ (costAt a U M) (x,(pack M).symm z) (1,0))
    (ha : 0 ≤ A) (budget : A*(1+6/c) ≤ B)
    (sm : ∀ t ∈ interval a.w, ∀ u, ContDiffAt ℝ 2 (costAt a U M) (t,u))
    (b : ∀ t ∈ interval a.w, ∀ u h v,
      |D₂ (costAt a U M) (t,u) (h,v) (h,v)| ≤ A*(h^2*massScale u+edges v)) :
    (model a M U k n x).Remainder (model a M U k n y) (y-x) (B*sites M*(y-x)^2) := by
  have price : A*(y-x)^2*((1+6/c)*sites M) ≤ B*sites M*(y-x)^2 := by
    have hn : 0 ≤ sites M := sq_nonneg _
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right budget hn)
      (sq_nonneg (y-x))]
  refine ⟨_, ((p.model_budget hm k n).mul (mul_nonneg ha (sq_nonneg (y-x)))).mono price, ?_⟩
  intro z
  let u := (pack M).symm z
  let f (t : ℝ) := costAt a U M (t,u)
  have diff : (model a M U k n y).K z - (model a M U k n x).K z = f y - f x := by
    simp only [(q.model_eq hm k n).1.1, (p.model_eq hm k n).1.1, potential, continued,
      f, costAt, u]
    abel
  have part (t) (ht : t ∈ interval a.w) := partial_derivatives _ u (sm t ht u)
  have zero : edges (0 : Field M) = 0 := by simpa using edges_smul u 0
  have second (t) (ht : t ∈ interval a.w) : |deriv (deriv f) t| ≤ A * massScale u := by
    unfold f
    rw [(part t ht).2.2]
    simpa only [one_pow, one_mul, zero, add_zero] using b t ht u 1 0
  have rem := spacing_remainder (J := interval a.w) (convex_Ioo _ _) f
    (fun t ht => (part t ht).1) second hx hy
  have first : deriv f x = fderiv ℝ (costAt a U M) (x, (pack M).symm z) (1,0) := (part x hx).2.1
  rw [diff, one, ← first, mul_neg, ← sub_eq_add_neg]
  change f y - f x - (y-x)*deriv f x ≤ A*(y-x)^2*massScale u
  exact (le_abs_self _).trans (rem.trans_eq (by ring))

end Orient.Vib.Mod
