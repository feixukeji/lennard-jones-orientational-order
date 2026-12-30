import Order.Triangle

noncomputable section
open LJ LJ.Local Real MeasureTheory
open scoped ENNReal
namespace Orient.Faces

def openTriangle (x y z : Plane) :=
  {p : Plane | ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ A+B < 1 ∧ p-x = A • (y-x) + B • (z-x)}

private lemma open_unit_volume :
    volume {u : Fin 2 → ℝ | 0 < u 0 ∧ 0 < u 1 ∧ u 0 + u 1 < 1} =
      ENNReal.ofReal (1/2) := by
  let T := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}
  refine ((volume_preserving_finTwoArrow ℝ).measure_preimage_equiv T).trans ?_
  have hm : MeasurableSet T :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))
  have slices : (fun x : ℝ => volume (Prod.mk x ⁻¹' T)) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (1-x)) := by
    funext x
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · have eq : Prod.mk x ⁻¹' T = Set.Ioo 0 (1-x) := by
        ext y
        simp only [T, Set.mem_preimage, Set.mem_ofPred_eq, hx.1, true_and, Set.mem_Ioo,
          lt_sub_iff_add_lt']
      rw [eq, Real.volume_Ioo, sub_zero, Set.indicator_of_mem hx]
    · have eq : Prod.mk x ⁻¹' T = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro y ⟨hx₀,hy₀,h⟩
        exact hx ⟨hx₀,(lt_add_of_pos_right x hy₀).trans h⟩
      rw [eq, measure_empty, Set.indicator_of_notMem hx]
  have hi : IntegrableOn (fun x : ℝ => 1-x) (Set.Icc 0 1) :=
    (continuous_const.sub continuous_id').integrableOn_Icc
  have hn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Icc 0 1)] (fun x => 1-x) :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hx => sub_nonneg.mpr hx.2
  rw [Measure.volume_eq_prod, Measure.prod_apply hm, slices, lintegral_indicator measurableSet_Ioo,
    restrict_Ioo_eq_restrict_Icc, ← ofReal_integral_eq_lintegral_ofReal hi hn,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun x => x) 1, integral_id]
  norm_num

theorem open_triangle (x y z : Plane) : MeasurableSet (openTriangle x y z) ∧
    volume (openTriangle x y z) = ENNReal.ofReal (|Local.cross (y-x) (z-x)| / 2) := by
  let v := y-x
  let w := z-x
  let U := {u : Fin 2 → ℝ | 0 < u 0 ∧ 0 < u 1 ∧ u 0 + u 1 < 1}
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![v 0, w 0; v 1, w 1]
  have hM (u : Fin 2 → ℝ) :
      Matrix.toLin' M u = WithLp.ofLp (u 0 • v + u 1 • w) := by
    funext i
    fin_cases i <;> simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      mul_comm]
  let S := (WithLp.ofLp : Plane → Fin 2 → ℝ) ⁻¹' (Matrix.toLin' M '' U)
  have eq : openTriangle x y z = (fun p => p-x) ⁻¹' S := by
    ext p
    constructor
    · rintro ⟨a,b,ha,hb,hab,h⟩
      exact ⟨![a,b],⟨ha,hb,hab⟩,(hM ![a,b]).trans (congrArg WithLp.ofLp h.symm)⟩
    · rintro ⟨u,⟨ha,hb,hab⟩,hu⟩
      exact ⟨u 0,u 1,ha,hb,hab,WithLp.ofLp_injective 2 (hu.symm.trans (hM u))⟩
  rw [eq]
  constructor
  · have ho : IsOpen U :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter
        ((isOpen_lt continuous_const (continuous_apply 1)).inter
          (isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const))
    have := ho.locallyCompactSpace
    have hU : IsSigmaCompact U := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
    have hm : MeasurableSet (Matrix.toLin' M '' U) := by
      obtain ⟨K,hK,cover⟩ := hU.image (Matrix.toLin' M).continuous_of_finiteDimensional
      rw [← cover]
      exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet
    have hS : MeasurableSet S := hm.preimage (PiLp.volume_preserving_ofLp (Fin 2)).measurable
    exact hS.preimage (continuous_id'.sub continuous_const).measurable
  have det : M.det = Local.cross v w := by
    unfold M
    rw [Matrix.det_fin_two_of, Local.cross, mul_comm (w 0)]
  refine (measure_preimage_add_right volume (-x) S).trans ?_
  refine ((PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage_equiv
    (f := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm) (Matrix.toLin' M '' U)).trans ?_
  rw [Measure.addHaar_image_linearMap, LinearMap.det_toLin', det,
    show volume U = ENNReal.ofReal (1/2) from open_unit_volume,
    ← ENNReal.ofReal_mul (abs_nonneg _), mul_one_div]

end Orient.Faces
