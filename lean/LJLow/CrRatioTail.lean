import LJLow.CrRatioOp

/-! # Lemma 11.4. Localized Young inequality and rapid tails -/

open MeasureTheory Set Filter Topology
open scoped Real FourierTransform SchwartzMap Convolution
namespace LJ.Low.Index
open LJ

private lemma wcs {w h : Plane → ℝ} {ε N : ℝ} (hε : 0 < ε) (hw : ∀ z, 0 ≤ w z)
    (hi : Integrable w) (hi' : Integrable fun z => w z * h z)
    (hi'' : Integrable fun z => w z * h z ^ 2) (he : (∫ z, w z) ≤ ε)
    (hn : 0 ≤ N) (hN : N ≤ ∫ z, w z * h z) :
    N ^ 2 ≤ ε * ∫ z, w z * h z ^ 2 := by
  have ht := integral_mono (hi'.const_mul (2 * ε * N))
    ((hi.const_mul (N ^ 2)).add (hi''.const_mul (ε ^ 2)))
    (show ∀ z, 2 * ε * N * (w z * h z) ≤ N ^ 2 * w z + ε ^ 2 * (w z * h z ^ 2)
      from fun z => by nlinarith only [mul_nonneg (hw z) (sq_nonneg (N - ε * h z))])
  simp only [Pi.add_apply] at ht
  rw [integral_add (hi.const_mul _) (hi''.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul] at ht
  apply le_of_mul_le_mul_left _ hε
  linarith only [ht, mul_le_mul_of_nonneg_left hN (show 0 ≤ 2 * ε * N by positivity),
    mul_le_mul_of_nonneg_left he (sq_nonneg N)]

theorem conv_tail {A : Set Plane} (hA : MeasurableSet A)
    (ψ g : 𝓢(Plane, ℂ)) {w : Plane → ℝ} (hw : ∀ z, 0 ≤ w z)
    (hi : Integrable w) {ε : ℝ} (hε : 0 < ε) (he : (∫ z, w z) ≤ ε)
    (hdom : ∀ x ∈ A, ∀ z, g (x - z) ≠ 0 → ‖ψ z‖ ≤ w z) :
    (∫ x in A, ‖conv ψ g x‖ ^ 2) ≤ ε ^ 2 * ∫ x, ‖g x‖ ^ 2 := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  let D := fun x => ‖g x‖ ^ 2
  have hd : Integrable D := sq_int g
  have hi2 := hi.integrable_convolution L hd
  calc
    _ ≤ ∫ x in A, ε * (w ⋆[L] D) x := by
      refine setIntegral_mono_on (sq_int _).integrableOn (hi2.const_mul _).integrableOn hA ?_
      intro x hx
      let H := fun z => ‖g (x - z)‖
      have hH : Continuous H := (g.continuous.comp (continuous_const.sub continuous_id)).norm
      have hh : ∀ z, ‖H z‖ ≤ SchwartzMap.seminorm ℝ 0 0 g := fun z => by
        unfold H; rw [norm_norm]
        exact SchwartzMap.norm_le_seminorm ℝ g _
      refine wcs (h := H) hε hw hi (hi.mul_bdd hH.aestronglyMeasurable (Eventually.of_forall hh))
        (hi.mul_bdd (c := (SchwartzMap.seminorm ℝ 0 0 g) ^ 2) (hH.pow 2).aestronglyMeasurable (Eventually.of_forall (fun z => ?_))) he
        (by positivity) ?_
      · rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hh z) 2
      · rw [conv_apply]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hu := (ψ.integrable (μ := volume)).norm.mul_bdd hH.aestronglyMeasurable (Eventually.of_forall hh)
        simp_rw [norm_mul]
        refine integral_mono hu (hi.mul_bdd hH.aestronglyMeasurable (Eventually.of_forall hh)) (fun z => ?_)
        by_cases hz : g (x - z) = 0
        · simp [H,hz]
        · exact mul_le_mul_of_nonneg_right (hdom x hx z hz) (norm_nonneg _)
    _ ≤ ∫ x, ε * (w ⋆[L] D) x := by
      apply setIntegral_le_integral (hi2.const_mul _)
      refine Eventually.of_forall (fun x => mul_nonneg hε.le (integral_nonneg (fun z => ?_)))
      exact mul_nonneg (hw z) (sq_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul,integral_convolution L hi hd,show L = ContinuousLinearMap.mul ℝ ℝ from rfl,
        ContinuousLinearMap.mul_apply',← mul_assoc,pow_two]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hε.le)
        (integral_nonneg fun _ => sq_nonneg _)

/-- The estimate is uniform in the input and both regions. The threshold
only depends on the quotient of the two kernels. -/
theorem conv_rapid (ψ : 𝓢(Plane, ℂ)) :
    ∀ᶠ β : ℝ in atTop, ∀ (A : Set Plane), MeasurableSet A →
    ∀ g : 𝓢(Plane, ℂ), (∀ x ∈ A, ∀ y, g y ≠ 0 → β ^ (1 / 300 : ℝ) ≤ 2 * dist x y) →
    (∫ x in A, ‖conv ψ g x‖ ^ 2) ≤ (1 / (2 * β ^ 2)) ^ 2 * ∫ x, ‖g x‖ ^ 2 := by
  let W := fun z : Plane => (2:ℝ) ^ 900 * (‖z‖ ^ 900 * ‖ψ z‖)
  have hw : Integrable W := (ψ.integrable_pow_mul volume 900).const_mul _
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 * ∫ z, W z)] with β hb hu
  intro A hA g hg
  refine conv_tail hA ψ g (w := fun z => (β ^ 3)⁻¹ * W z) (fun z => ?_)
    (hw.const_mul _) (by positivity) ?_ ?_
  · unfold W; positivity
  · rw [integral_const_mul, inv_mul_le_iff₀ (by positivity : 0 < β ^ 3)]
    field_simp
    linarith
  · intro x hx z hz
    have h := hg x hx (x-z) hz
    rw [dist_eq_norm,sub_sub_cancel] at h
    have he := pow_le_pow_left₀ (by positivity) h 900
    rw [← Real.rpow_mul_natCast hb.le,show (1 / 300 : ℝ) * (↑(900 : ℕ) : ℝ) = (↑(3 : ℕ) : ℝ)
      by norm_num,Real.rpow_natCast,mul_pow] at he
    rw [le_inv_mul_iff₀ (by positivity : 0 < β ^ 3)]
    unfold W
    rw [← mul_assoc _ (‖z‖ ^ 900)]
    exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

end LJ.Low.Index
