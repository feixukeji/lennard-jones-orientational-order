import Orient.Evo.Period

/-! From the scaled displacement field to labelled positions. Translation
and rotation preserve product volume, and each planar site costs `β⁻¹`. -/
noncomputable section
open MeasureTheory Set LJ LJ.Local
open scoped Classical ENNReal
namespace Orient.Evo

variable {ι : Type} {β : ℝ}

def displacement (β : ℝ) (θ : ℝ) (T y : ι → Plane) :=
  Real.sqrt β • (fun i => (rotP θ).symm (y i-T i))

def positions (β : ℝ) (θ : ℝ) (T u : ι → Plane) :=
  fun i => T i + (Real.sqrt β)⁻¹ • rotP θ (u i)

lemma positions_displacement (hb : 0 < β) (θ : ℝ) (T y : ι → Plane) :
    positions β θ T (displacement β θ T y) = y := by
  funext i
  simp only [positions,displacement,Pi.smul_apply,map_smul,
    LinearIsometryEquiv.apply_symm_apply,inv_smul_smul₀ (Real.sqrt_pos.mpr hb).ne',
    add_sub_cancel]

lemma displacement_sub (β θ : ℝ) (T y : ι → Plane) (i : ι) :
    ‖displacement β θ T y i‖ = Real.sqrt β * ‖y i-T i‖ := by
  simp only [displacement,Pi.smul_apply,norm_smul,LinearIsometryEquiv.norm_map,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

lemma displacement_edge (β θ : ℝ) (T y : ι → Plane) (i k : ι) :
    ‖displacement β θ T y i-displacement β θ T y k‖ =
      Real.sqrt β * ‖y i-y k-(T i-T k)‖ := by
  simp only [displacement,Pi.smul_apply,← smul_sub,← map_sub,norm_smul,
    LinearIsometryEquiv.norm_map,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [sub_sub_sub_comm]

lemma jacobian [Fintype ι] (hb : 0 < β) (θ : ℝ) (T : ι → Plane) (f : (ι → Plane) → ℝ≥0∞) :
    (∫⁻ y, f (displacement β θ T y)) =
      (ENNReal.ofReal (β^Fintype.card ι))⁻¹ * ∫⁻ u, f u := by
  let g := fun x : ι → Plane => (fun i => (rotP θ).symm (x i))
  have m : MeasurePreserving g volume volume :=
    volume_preserving_pi (f := fun _ : ι => (rotP θ).symm) fun _ =>
      (rotP θ).symm.measurePreserving
  have em : MeasurableEmbedding g :=
    (MeasurableEquiv.piCongrRight (fun _ : ι => (rotP θ).symm.toMeasurableEquiv)).measurableEmbedding
  let h := fun y : ι → Plane => y - T
  have eh : MeasurableEmbedding h :=
    (Homeomorph.subRight T).isClosedEmbedding.measurableEmbedding
  have a := (m.comp (measurePreserving_sub_right volume T)).lintegral_comp_emb
    (em.comp eh) (fun u => f (Real.sqrt β • u))
  let u := fun y : ι → Plane => Real.sqrt β • y
  have hu : MeasurableEmbedding u :=
    (Homeomorph.smulOfNeZero (Real.sqrt β) (Real.sqrt_pos.mpr hb).ne').isClosedEmbedding.measurableEmbedding
  have rank : Module.finrank ℝ (ι → Plane) = 2 * Fintype.card ι := by
    rw [Module.finrank_pi_fintype]
    simp [Plane,finrank_euclideanSpace,mul_comm]
  have sm : volume.map u = (ENNReal.ofReal (β^Fintype.card ι))⁻¹ • volume := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hu.measurable hs,Measure.smul_apply,smul_eq_mul]
    unfold u
    rw [Measure.addHaar_preimage_smul volume (Real.sqrt_pos.mpr hb).ne',rank,pow_mul,
      Real.sq_sqrt hb.le,abs_of_pos (by positivity),ENNReal.ofReal_inv_of_pos (by positivity)]
  refine a.trans ?_
  change ∫⁻ y, f (u y) = _
  rw [← hu.lintegral_map,sm,lintegral_smul_measure,smul_eq_mul]

end Orient.Evo
