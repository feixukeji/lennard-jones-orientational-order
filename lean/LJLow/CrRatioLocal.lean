import LJLow.CrRatioTail
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Comparing the fields on separated regions -/

open MeasureTheory Set Filter Topology
open scoped Real ContDiff FourierTransform SchwartzMap
namespace LJ.Low.Index
open LJ

lemma split {A U : Set Plane} {ρ : ℝ} (hr : 0 < ρ) (hU : Bornology.IsBounded U)
    (hm : MeasurableSet U) (hsep : ∀ x ∈ A, ∀ y ∈ U, ρ ≤ dist x y) (g : 𝓢(Plane, ℂ)) :
    ∃ f : 𝓢(Plane, ℂ), (∀ x ∈ A, ∀ y, f y ≠ 0 → ρ ≤ 2 * dist x y) ∧
      (∫ x, ‖f x‖ ^ 2) ≤ (∫ x, ‖g x‖ ^ 2) ∧
      (∫ x, ‖(g - f) x‖ ^ 2) ≤ ∫ x in Uᶜ, ‖g x‖ ^ 2 := by
  obtain ⟨c,hc,hc1,hc2,hc3⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    Metric.isOpen_thickening isClosed_closure (Metric.closure_subset_thickening (half_pos hr) U)
  have hcs : HasCompactSupport c := by
    rw [HasCompactSupport,tsupport,hc2]
    exact hU.thickening.isCompact_closure
  let v := fun x => (c x : ℂ) * g x
  have hv : ContDiff ℝ ∞ v := (Complex.ofRealCLM.contDiff.comp hc).mul (g.smooth _)
  have hcs' : HasCompactSupport v := (hcs.comp_left (g := fun a : ℝ => (a : ℂ)) (by simp)).mul_right
  let f := hcs'.toSchwartzMap hv
  have he : ∀ x, f x = (c x : ℂ) * g x := fun _ => rfl
  have hb : ∀ x, c x ∈ Icc (0:ℝ) 1 := fun x => hc1 (mem_range_self _)
  refine ⟨f,fun x hx y hy => ?_,integral_mono (sq_int _) (sq_int _) (fun x => ?_),?_⟩
  · have hmem : y ∈ Function.support c := by
      by_contra hn
      have hcy := not_ne_iff.mp hn
      exact hy (by rw [he,hcy];simp)
    rw [hc2] at hmem
    obtain ⟨z,hz,hzy⟩ := Metric.mem_thickening_iff.mp hmem
    linarith only [hsep x hx z hz,dist_triangle x y z,hzy]
  · rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb x).1]
    exact pow_le_pow_left₀ (mul_nonneg (hb x).1 (norm_nonneg _)) (mul_le_of_le_one_left (norm_nonneg _) (hb x).2) _
  · rw [← integral_indicator hm.compl]
    refine integral_mono (sq_int _) ((sq_int g).indicator hm.compl) (fun x => ?_)
    rw [sub_apply,he]
    by_cases hx : x ∈ U
    · rw [(hc3 x).mp (subset_closure hx),indicator_of_notMem (notMem_compl_iff.mpr hx)]
      simp
    rw [indicator_of_mem (mem_compl hx),← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hb x).2)]
    exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr (hb x).2) (norm_nonneg _)) (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hb x).1])) _

theorem local_norm {ψ : 𝓢(Plane, ℂ)} (hψ : ∀ t, ‖𝓕 ψ t‖ ≤ 2) :
    ∀ᶠ β : ℝ in atTop, ∀ A U : Set Plane, MeasurableSet A → MeasurableSet U →
      Bornology.IsBounded U → (∀ x ∈ A, ∀ y ∈ U, β ^ (1 / 300 : ℝ) ≤ dist x y) →
      ∀ g : 𝓢(Plane, ℂ), (∫ x in A, ‖conv ψ g x‖ ^ 2) ≤
        8 * (∫ x in Uᶜ, ‖g x‖ ^ 2) + (β ^ 4)⁻¹ / 2 * ∫ x, ‖g x‖ ^ 2 := by
  filter_upwards [eventually_gt_atTop (0:ℝ), conv_rapid ψ] with β hb ht
  intro A U hA hU hu hs g
  obtain ⟨f,hf,hfi,hgi⟩ := split (by positivity) hu hU hs g
  have he := (ht A hA f hf).trans (mul_le_mul_of_nonneg_left hfi (sq_nonneg _))
  have he' := (setIntegral_le_integral (s := A) (sq_int (conv ψ (g-f)))
    (Eventually.of_forall fun x => sq_nonneg _)).trans ((conv_l2 hψ (g-f)).trans
      (mul_le_mul_of_nonneg_left hgi (by norm_num)))
  calc
    _ ≤ ∫ x in A, 2 * ‖conv ψ (g - f) x‖ ^ 2 + 2 * ‖conv ψ f x‖ ^ 2 := by
      refine setIntegral_mono_on (sq_int _).integrableOn
        (((sq_int _).const_mul _).integrableOn.add ((sq_int _).const_mul _).integrableOn) hA ?_
      intro x _
      have hh := norm_add_le (conv ψ (g-f) x) (conv ψ f x)
      rw [← add_apply,← map_add,sub_add_cancel] at hh
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hh 2, sq_nonneg (‖conv ψ (g-f) x‖ - ‖conv ψ f x‖)]
    _ ≤ _ := by
      rw [integral_add ((sq_int _).integrableOn.const_mul _) ((sq_int _).integrableOn.const_mul _),
        integral_const_mul,integral_const_mul,show (β ^ 4)⁻¹ / 2 = 2 * (1 / (2 * β ^ 2)) ^ 2 by
          field_simp]
      linarith only [he,he']

end LJ.Low.Index
