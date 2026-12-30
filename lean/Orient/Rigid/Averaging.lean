import Orient.Rigid.Depth
import Orient.Rigid.Oscillation

/-! Distribute the error density at `y` uniformly over a disc centred at
`y` of radius proportional to its depth. Integrating in the reverse order
controls all the short-segment error bounds simultaneously. -/
open LJ MeasureTheory Metric Set Filter
noncomputable section
namespace Orient.Rigid

def weight (D : Set Plane) (B : ℝ) (e : Plane → ℝ) (x y : Plane) :=
  if dist x y ≤ B * depth D y then e y / (depth D y)^2 else 0

variable {D : Set Plane} {x y : Plane} {B : ℝ} {e : Plane → ℝ}

lemma weight_pos (h : ∀ y, 0 ≤ e y) (D : Set Plane) (B : ℝ) (x y : Plane) :
    0 ≤ weight D B e x y := by
  unfold weight
  split
  · exact div_nonneg (h _) (sq_nonneg _)
  · exact le_rfl

private lemma column (h : Body D) (hB : 0 < B) (_hp : ∀ y, 0 ≤ e y) (hy : y ∈ D) :
    Integrable (fun x => weight D B e x y) ∧
      (∫ x, weight D B e x y) = (B^2 * area₁) * e y := by
  have hd := h.pos hy
  let S := closedBall y (B * depth D y)
  have eq : (fun x => weight D B e x y) = S.indicator (fun _ => e y / (depth D y)^2) := by
    ext x
    simp only [weight,S,Set.indicator,mem_closedBall]
  rw [eq,integrable_indicator_iff measurableSet_closedBall, integral_indicator measurableSet_closedBall,
    setIntegral_const,smul_eq_mul,disc_area _ (by positivity)]
  exact ⟨integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne,by field_simp⟩

theorem weight_integral (h : Body D) (hB : 0 < B) (he : IntegrableOn e D)
    (hp : ∀ y, 0 ≤ e y) :
    (∀ᵐ x ∂volume.restrict D, IntegrableOn (weight D B e x) D) ∧
    IntegrableOn (fun x => ∫ y in D, weight D B e x y) D ∧
    (∫ x in D, ∫ y in D, weight D B e x y) ≤ (B^2 * area₁) * ∫ y in D, e y := by
  let μ : Measure Plane := volume.restrict D
  have hm : AEStronglyMeasurable (Function.uncurry (weight D B e)) (volume.prod μ) := by
    have s : MeasurableSet {p : Plane × Plane | dist p.1 p.2 ≤ B * depth D p.2} :=
      (isClosed_le (continuous_fst.dist continuous_snd)
        (continuous_const.mul (h.cont.comp continuous_snd))).measurableSet
    have m : AEMeasurable (fun p : Plane × Plane => e p.2 / (depth D p.2)^2) (volume.prod μ) :=
      (he.aestronglyMeasurable.comp_snd (μ := volume)).aemeasurable.div
        ((h.cont.comp continuous_snd).measurable.pow_const 2).aemeasurable
    exact m.aestronglyMeasurable.indicator s
  have ii : Integrable (Function.uncurry (weight D B e)) (volume.prod μ) := by
    rw [integrable_prod_iff' hm]
    constructor
    · filter_upwards [ae_restrict_mem h.op.measurableSet] with y hy
      exact (column h hB hp hy).1
    apply (he.const_mul (B^2 * area₁)).congr
    filter_upwards [ae_restrict_mem h.op.measurableSet] with y hy
    simp only [Function.uncurry, Real.norm_of_nonneg (weight_pos hp _ _ _ _)]
    exact (column h hB hp hy).2.symm
  have it : Integrable (fun x => ∫ y in D, weight D B e x y) :=
    ii.integral_prod_left
  refine ⟨ae_restrict_of_ae ii.prod_right_ae,it.integrableOn,?_⟩
  apply (integral_mono_measure Measure.restrict_le_self
    (.of_forall fun x => integral_nonneg (weight_pos hp D B x)) it).trans
  rw [integral_integral_swap ii, ← integral_const_mul]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem h.op.measurableSet] with y hy
  exact (column h hB hp hy).2

end Orient.Rigid
