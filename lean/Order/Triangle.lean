import Orient.Records
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open LJ LJ.Local MeasureTheory
namespace Orient

private def unitTriangle : Set (Fin 2 → ℝ) :=
  {z | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1}

private theorem unitTriangle_volume : volume unitTriangle = ENNReal.ofReal (1 / 2) := by
  let T := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
  refine ((volume_preserving_finTwoArrow ℝ).measure_preimage_equiv T).trans ?_
  have hm : MeasurableSet T :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))
  -- The vertical section is [0, 1 - x] for x ∈ [0, 1] and empty elsewhere.
  have hs : (fun x : ℝ => volume (Prod.mk x ⁻¹' T)) =
      (Set.Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (1 - x)) := by
    funext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have e : Prod.mk x ⁻¹' T = Set.Icc 0 (1 - x) := by
        ext y
        simp only [T, Set.mem_preimage, Set.mem_ofPred_eq, hx.1, true_and, Set.mem_Icc,
          le_sub_iff_add_le']
      rw [e, Real.volume_Icc, sub_zero, Set.indicator_of_mem hx]
    · have e : Prod.mk x ⁻¹' T = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro y ⟨hx₀, hy₀, h⟩
        exact hx ⟨hx₀, (le_add_of_nonneg_right hy₀).trans h⟩
      rw [e, measure_empty, Set.indicator_of_notMem hx]
  have hi : IntegrableOn (fun x : ℝ => 1 - x) (Set.Icc 0 1) :=
    (continuous_const.sub continuous_id').integrableOn_Icc
  have hn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Icc 0 1)] (fun x => 1 - x) :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hx => sub_nonneg.mpr hx.2
  rw [Measure.volume_eq_prod, Measure.prod_apply hm, hs, lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hi hn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun x => x) 1, integral_id]
  norm_num

theorem triangle_volume (v w : Plane) :
    volume {x : Plane | ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A+B ≤ 1 ∧ x = A • v + B • w} =
      ENNReal.ofReal (|Local.cross v w| / 2) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![v 0, w 0; v 1, w 1]
  have hM (z : Fin 2 → ℝ) :
      Matrix.toLin' M z = WithLp.ofLp (z 0 • v + z 1 • w) := by
    funext i
    fin_cases i <;> simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      mul_comm]
  have him : {x : Plane | ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A+B ≤ 1 ∧ x = A • v + B • w} =
      (WithLp.ofLp : Plane → Fin 2 → ℝ) ⁻¹' (Matrix.toLin' M '' unitTriangle) := by
    ext x
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      exact ⟨![a, b], ⟨ha, hb, hab⟩, hM ![a, b]⟩
    · rintro ⟨z, ⟨ha, hb, hab⟩, hz⟩
      exact ⟨z 0, z 1, ha, hb, hab, WithLp.ofLp_injective 2 (hz.symm.trans (hM z))⟩
  have hdet : M.det = Local.cross v w := by
    unfold M
    rw [Matrix.det_fin_two_of, Local.cross, mul_comm (w 0)]
  rw [him]
  refine ((PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage_equiv
    (f := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm) (Matrix.toLin' M '' unitTriangle)).trans ?_
  -- The image formula also covers singular matrices.
  rw [Measure.addHaar_image_linearMap, LinearMap.det_toLin', hdet, unitTriangle_volume,
    ← ENNReal.ofReal_mul (abs_nonneg _), mul_one_div]

end Orient
