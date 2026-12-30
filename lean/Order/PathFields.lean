import Order.AnnulusMotion
import Order.LossRow

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def midField (R : ℕ) (x y : Patch) :=
  (2:ℝ)⁻¹ • (restrict (Ring R) x + restrict (Ring R) y)

def nearPath (a : Params) (l : ℝ) (R : ℕ) (x y : Patch) (s : Ring R → ℝ) :=
  let m := midField R x y
  let v := halfDifference R x y
  (∀ t ∈ Set.Icc (0:ℝ) 1, ∀ r ∈ Set.Icc (-1:ℝ) 1,
    ringClose a l (Ring R) (m+r • (v-t • mult (drop s) v))) ∧
  ∀ t ∈ Set.Icc (-1:ℝ) 1, ∀ r ∈ Set.Icc (-1:ℝ) 1,
    ringClose a l (Ring R) (m+t • mult (pos s) v+r • mult (neg s) v)

private lemma blend_bound {u v : Plane} {H g : ℝ} (hu : ‖u‖ ≤ H) (hv : ‖v‖ ≤ H)
    (hg : |g| ≤ 1) :
    ‖(2:ℝ)⁻¹ • (u+v) + g • ((2:ℝ)⁻¹ • (u-v))‖ ≤ H := by
  obtain ⟨lo, hi⟩ := abs_le.mp hg
  have a : 0 ≤ (1+g)/2 := by linarith
  have b : 0 ≤ (1-g)/2 := by linarith
  rw [show (2:ℝ)⁻¹ • (u+v) + g • ((2:ℝ)⁻¹ • (u-v)) =
    ((1+g)/2) • u + ((1-g)/2) • v by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg a, Real.norm_of_nonneg b]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu a)
    (mul_le_mul_of_nonneg_left hv b)).trans_eq (by ring)

theorem near_paths {a : Params} {l H P : ℝ} {R : ℕ} {x y : Patch} {s : Ring R → ℝ}
    (m : Vib.Margin a l) (hp : 0 ≤ P) (hh : 0 ≤ H)
    (large : 10*H ≤ a.pairTol * √a.β * l * R)
    (small : 100*P*H ≤ a.pairTol * √a.β * l)
    (sx : ∀ i ∈ Ring R, ‖x i‖ ≤ H) (sy : ∀ i ∈ Ring R, ‖y i‖ ≤ H)
    (dx : ∀ i ∈ Ring R, ∀ j ∈ Ring R, hex (j-i) = 1 →
      ‖x j-x i‖ ≤ a.pairTol * √a.β * l / 100)
    (dy : ∀ i ∈ Ring R, ∀ j ∈ Ring R, hex (j-i) = 1 →
      ‖y j-y i‖ ≤ a.pairTol * √a.β * l / 100)
    (hs : ∀ i, |s i| ≤ 1)
    (slow : ∀ i j : Ring R, hex (j.val-i.val) = 1 → |s j-s i| ≤ P) :
    nearPath a l R x y s := by
  let v := halfDifference R x y
  let mid := midField R x y
  have amp (i : Ring R) : ‖v i‖ ≤ H := by
    change ‖(2:ℝ)⁻¹ • (x i-y i)‖ ≤ H
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith only [norm_sub_le (x i) (y i), sx i i.property, sy i i.property]
  have good (g : Ring R → ℝ) (unit : ∀ i, |g i| ≤ 1)
      (lip : ∀ i j : Ring R, hex (j.val-i.val) = 1 → |g j-g i| ≤ 2*P) :
      ringClose a l (Ring R) (mid + mult g v) := by
    refine ring_close m large _ (fun i => blend_bound (sx i i.property) (sy i i.property)
      (unit i)) ?_
    intro i j edge
    have fixed := blend_bound (dx _ i.property _ j.property edge)
      (dy _ i.property _ j.property edge) (unit j)
    have extra : ‖(g j-g i) • v i‖ ≤ 2*P*H := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (lip i j edge) (amp i) (norm_nonneg _) (by positivity)
    have diff : (mid + mult g v) j - (mid + mult g v) i =
        ((2:ℝ)⁻¹ • ((x j-x i)+(y j-y i)) + g j • ((2:ℝ)⁻¹ • ((x j-x i)-(y j-y i)))) +
          (g j-g i) • v i := by
      simp only [mid, v, midField, halfDifference, mult, restrict, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
      module
    rw [diff]
    refine (norm_add_le _ _).trans ((add_le_add fixed extra).trans ?_)
    linarith only [small, mul_nonneg hp hh]
  have contract {r : ℝ} (hr : r ∈ Set.Icc (-1:ℝ) 1) (u : ℝ) : |r*u| ≤ |u| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hr)
  constructor
  · intro t ht r hr
    let g := fun i => r*(1-t*(1-|s i|))
    have eq : r • (v-t • mult (drop s) v) = mult g v := by
      funext i
      simp only [g, mult, drop, Pi.smul_apply, Pi.sub_apply, mul_smul, sub_smul, one_smul]
    change ringClose a l (Ring R) (mid + r • (v-t • mult (drop s) v))
    rw [eq]
    refine good g (fun i => (contract hr _).trans ?_) ?_
    · have a := sub_nonneg.mpr (hs i)
      rw [abs_le]
      constructor <;> linarith only [mul_nonneg ht.1 a, mul_le_of_le_one_left a ht.2,
        abs_nonneg (s i)]
    intro i j edge
    unfold g
    rw [← mul_sub, sub_sub_sub_cancel_left, ← mul_sub, sub_sub_sub_cancel_left]
    exact (contract hr _).trans ((contract ⟨by linarith only [ht.1], ht.2⟩ _).trans
      ((abs_abs_sub_abs_le _ _).trans ((slow i j edge).trans (by linarith only [hp]))))
  intro t ht r hr
  let g := fun i => t*pos s i + r*neg s i
  have eq : mid + t • mult (pos s) v + r • mult (neg s) v = mid + mult g v := by
    funext i
    simp only [g, mult, Pi.smul_apply, Pi.add_apply, add_smul, mul_smul, add_assoc]
  change ringClose a l (Ring R) (mid + t • mult (pos s) v + r • mult (neg s) v)
  rw [eq]
  refine good g ?_ ?_
  · intro i
    rcases le_total 0 (s i) with h|h
    · simpa only [g, pos, neg, max_eq_left h, max_eq_right (neg_nonpos.mpr h), mul_zero,
        add_zero] using (contract ht (s i)).trans (hs i)
    simpa only [g, pos, neg, max_eq_right h, max_eq_left (neg_nonneg.mpr h), mul_zero,
      zero_add, mul_neg, abs_neg] using (contract hr (s i)).trans (hs i)
  intro i j edge
  unfold g
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub, two_mul]
  refine (abs_add_le _ _).trans (add_le_add ((contract ht _).trans ?_) ((contract hr _).trans ?_))
  · exact (abs_max_sub_max_le_abs _ _ _).trans (slow i j edge)
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [neg_sub_neg, abs_sub_comm]
  exact slow i j edge

end Orient.Swap.Str
