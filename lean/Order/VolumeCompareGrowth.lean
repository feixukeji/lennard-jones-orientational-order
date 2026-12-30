import Order.VolumeCompareDefs

/-! Supremum comparison with a source proportional to one plus the
current upper bound. The index set need not have a maximizing element. -/
noncomputable section
open Set
namespace Orient.Evo.Volume.Compare
open StrongFlow

theorem growth {ι : Type} {f v : ι → ℝ → ℝ} {b m K M : ℝ}
    (hb : 0 ≤ b) (hm : 0 ≤ m) (hk : 0 ≤ K) (hM : 0 ≤ M)
    (der : ∀ i, ∀ t ∈ time, HasDerivWithinAt (f i) (v i t) time t)
    (init : ∀ i, f i 0 ≤ b) (speed : ∀ i, ∀ t ∈ time, |v i t| ≤ M)
    (step : ∀ t ∈ time, ∀ B : ℝ, 0 ≤ B → (∀ i, f i t ≤ B) →
      ∀ i, v i t ≤ K*(B-f i t) + m*(1+B)) :
    ∀ t ∈ time, ∀ i, f i t ≤ (1+b)*Real.exp m - 1 := by
  let g := fun i t => Real.exp (-m*t) * (1+f i t) - (1+b)
  let d := fun i t => Real.exp (-m*t)*(-m)*(1+f i t) + Real.exp (-m*t)*v i t
  let barrier := fun t S => (1+b+S)*Real.exp (m*t) - 1
  have test (i t S) : g i t ≤ S ↔ f i t ≤ barrier t S := by
    unfold g barrier
    rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul, sub_le_iff_le_add,
      div_le_iff₀ (Real.exp_pos _), add_comm S]
    constructor <;> intro h <;> linarith only [h]
  have large (t) (ht : t ∈ time) (S) (hS : 0 ≤ S) : b+S ≤ barrier t S := by
    have h := le_mul_of_one_le_right (by positivity : 0 ≤ 1+b+S)
      (Real.one_le_exp (mul_nonneg hm ht.1))
    unfold barrier
    linarith only [h]
  have dg (i) (t) (ht : t ∈ time) : HasDerivWithinAt (g i) (d i t) time t := by
    have e := ((hasDerivWithinAt_id t time).const_mul (-m)).exp
    rw [mul_one] at e
    exact (e.mul ((der i t ht).const_add 1)).sub_const (1+b)
  have start (i) : g i 0 ≤ 0 := (test i 0 0).mpr (by simpa [barrier] using init i)
  have upper (i) (t) (ht : t ∈ time) : g i t ≤ M := by
    have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := v i) (C := M) (der i) (fun u hu => by rw [Real.norm_eq_abs]; exact speed i u hu)
      (left_mem_Icc.mpr zero_le_one) ht
    rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at h
    have le := (le_abs_self _).trans (h.trans (mul_le_of_le_one_right hM ht.2))
    exact (test i t M).mpr ((show f i t ≤ b+M by linarith only [init i, le]).trans
      (large t ht M hM))
  have rule (t) (ht : t ∈ time) (S : ℝ) (hS : 0 ≤ S) (up : ∀ i, g i t ≤ S) (i) :
      d i t ≤ (K+m)*(S-g i t) := by
    have u := step t ht (barrier t S) ((add_nonneg hb hS).trans (large t ht S hS))
      (fun a => (test a t S).mp (up a)) i
    unfold d g
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left u (Real.exp_pos (-m*t)).le)).trans_eq ?_
    unfold barrier
    rw [neg_mul, Real.exp_neg]
    field_simp
    ring
  have result := comparison dg start ⟨M, upper⟩ (add_nonneg hk hm) rule
  intro t ht i
  refine ((test i t 0).mp (result i t ht)).trans ?_
  unfold barrier
  rw [add_zero]
  exact sub_le_sub (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right hm ht.2)) (by positivity)) le_rfl

end Orient.Evo.Volume.Compare
