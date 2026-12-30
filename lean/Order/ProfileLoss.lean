import Order.ProfileEnds
import Orient.Swap.Str.Smooth

noncomputable section
open Real Set
namespace Orient.Swap.Str

private lemma sigma_magnitude (t : ℝ) : |sigma t| = theta t^2 := by
  rw [sigma, abs_mul, abs_abs, ← pow_two, sq_abs]

private lemma smooth_drop_root : ContDiff ℝ 1 (fun t => √(1-|sigma t|)) := by
  have eq : (fun t => √(1-|sigma t|)) = fun t => 2*((1-t)^96*t^96)/denom t := by
    funext t
    have sq : (2*((1-t)^96*t^96)/denom t)^2 = 1-theta t^2 := by
      rw [theta, div_pow, div_pow, eq_sub_iff_add_eq, ← add_div,
        div_eq_iff (pow_ne_zero 2 (denom_pos t).ne')]
      unfold denom
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      generalize (1-t)^192 = a
      generalize t^192 = b
      ring
    have pos := denom_pos t
    rw [sigma_magnitude, ← sq, Real.sqrt_sq (by positivity)]
  rw [eq]
  exact ContDiff.div (by fun_prop) (by unfold denom; fun_prop) fun t => (denom_pos t).ne'

private lemma loss_formula (s t : ℝ) :
    lossKernel sigma s t =
      ((√(1-|sigma s|) * √|sigma t| - √(1-|sigma t|) * √|sigma s|)^2 +
        (|sigma s| * |sigma t| - sigma s*sigma t))/2 := by
  have part_pos (x : ℝ) : max x 0 = (|x|+x)/2 := by
    rcases le_total x 0 with h|h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    rw [max_eq_left h, abs_of_nonneg h]; ring
  simp only [lossKernel, error, one_mul, sub_sub_cancel, part_pos, abs_neg]
  ring

private lemma loss_endpoint {s t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (edge : s = 0 ∨ s = 1) :
    lossKernel sigma s t ≤ 2*4^192*|s-t|^3 := by
  have unit : |sigma s| = 1 := by
    rcases edge with rfl|rfl <;> norm_num [sigma, theta, denom]
  have nn : 0 ≤ 1-|sigma t| := by
    rw [sigma_magnitude, ← sq_abs]
    exact sub_nonneg.mpr (pow_le_one₀ (abs_nonneg _) (theta_le t))
  have value : lossKernel sigma s t = (1-sigma s*sigma t)/2 := by
    rw [loss_formula, unit, sub_self, Real.sqrt_zero, Real.sqrt_one, zero_mul, mul_one,
      zero_sub, neg_sq, Real.sq_sqrt nn]
    ring
  have dist : |s-t| ≤ 1 := by
    rcases edge with rfl|rfl <;> rw [abs_le] <;> constructor <;> linarith only [ht.1, ht.2]
  refine le_trans (b := 2*(4*|s-t|)^192) ?_ ?_
  · rw [value]
    rcases edge with rfl|rfl
    · rw [show sigma 0 = 1 by norm_num [sigma, theta, denom]]
      refine le_trans ?_ ((profile_extreme ht (abs_nonneg (0-t))).1 ?_)
      · unfold part
        linarith only [neg_le_abs ((1+sigma t)/2-1)]
      linarith only [neg_le_abs (0-t), ht.1]
    rw [show sigma 1 = -1 by norm_num [sigma, theta, denom]]
    refine le_trans ?_ ((profile_extreme ht (abs_nonneg (1-t))).2 ?_)
    · unfold part
      linarith only [le_abs_self ((1+sigma t)/2-0)]
    linarith only [le_abs_self (1-t), ht.2]
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg _) dist (by decide))
    (by positivity)

theorem profile_loss :
    ∃ B : ℝ, 0 < B ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      lossKernel sigma s t ≤ B*|s-t|^2 ∧
      (s = 0 ∨ s = 1 → lossKernel sigma s t ≤ B*|s-t|^3) := by
  obtain ⟨C, _, lip⟩ := profile_lipschitz
  obtain ⟨D, drop⟩ := smooth_drop_root.contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc (0:ℝ) 1) isCompact_Icc
  let K := (((D:ℝ)+C)^2 + C^2)/2
  refine ⟨max K (2*4^192), lt_of_lt_of_le (by positivity) (le_max_right _ _),
    fun s hs t ht => ⟨?_, fun edge => ?_⟩⟩
  · obtain ⟨_, ds, dt⟩ := lip s hs t ht
    have dr := drop.dist_le_mul s hs t ht
    simp only [Real.dist_eq] at dr
    have cross : |√(1-|sigma s|) * √|sigma t| - √(1-|sigma t|) * √(|sigma s|)| ≤
        ((D:ℝ)+C)*|s-t| := by
      rw [show √|sigma t| = |theta t| by rw [sigma_magnitude, Real.sqrt_sq_eq_abs],
        show √|sigma s| = |theta s| by rw [sigma_magnitude, Real.sqrt_sq_eq_abs], add_mul]
      refine (abs_sub_le _ (√(1-|sigma t|)*|theta t|) _).trans ?_
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (theta_le t)).trans dr) ?_
      refine (mul_le_of_le_one_left (abs_nonneg _)
        (Real.sqrt_le_one.mpr (sub_le_self _ (abs_nonneg _)))).trans ?_
      rw [abs_sub_comm |theta t|]
      exact (abs_abs_sub_abs_le _ _).trans dt
    have sq := pow_le_pow_left₀ (abs_nonneg _) cross 2
    have sign := pow_le_pow_left₀ (abs_nonneg _) ds 2
    have gap := sq_nonneg (|sigma s|-|sigma t|)
    rw [sub_sq, sq_abs, sq_abs] at gap
    rw [sq_abs] at sq sign
    rw [loss_formula]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left K _) (sq_nonneg _))
    unfold K
    linarith only [sq, sign, gap, sq_nonneg (sigma s-sigma t)]
  exact (loss_endpoint ht edge).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (pow_nonneg (abs_nonneg _) _))

end Orient.Swap.Str
