import Order.MassiveInput
import Order.WallUnder

/-! On the centred law of a record, the regularized penalties are
bounded by the actual retained wall cost, with multiplicity. -/
noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Vib.Pinned
open FinVol

variable {b : Record} {Q : Measure b.Space} {F : b.Space → ℝ} {β E B : ℝ}
  {L : List (b.Space → ℝ≥0∞)} {A : Frames b}
  (W : WallList b L A β Q) (skip : Finset (Fin L.length)) (n : ℕ)

lemma retained (x : b.Space) :
    ENNReal.ofReal (∑ i, billAt W skip n i (toInput b A β Q x)) ≤ paid b L skip x := by
  rw [bill_sum_eq]
  unfold Mod.penalty
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
    Radial.nonneg (Radial.join_mem n).2 _)]
  refine sum_le_sum fun i _ => ?_
  rw [(W i).eq x]
  exact Radial.cut_le_wall _ _

lemma input_expectation [IsProbabilityMeasure Q] (int : Integrable id Q)
    (bound : ∀ᵐ x ∂Q, ‖x‖ ≤ B) (cont : Continuous F)
    {f : b.Space → ℝ} (meas : AEStronglyMeasurable f Q) (J : b.Space →L[ℝ] ℝ)
    (est : ∀ᵐ x ∂Q, let y := ∫ z, z ∂Q
      |f x + F (√β • (x-y)) - (f y + J (x-y))| ≤ E)
    (finite : (∫⁻ x, paid b L skip x ∂Q) ≠ ⊤) :
    let P := inputLaw b A β Q
    Integrable (regularized F W skip n) P ∧
      (∫ v, regularized F W skip n v ∂P) + (∫ x, f x ∂Q) -
        (∫⁻ x, paid b L skip x ∂Q).toReal ≤ f (∫ x, x ∂Q) + E := by
  intro P
  let y := ∫ z, z ∂Q
  let T := toInput b A β Q
  let Z := fun x => ∑ i, billAt W skip n i x
  have normZ : Continuous Z := (bills_smooth W skip n).1.continuous
  have t : Continuous T := by unfold T toInput centered; fun_prop
  have p : MeasurePreserving T Q P := input_preserves _ _ _
  have fee : Integrable (fun x => Z (T x)) Q :=
    compact_integrable (normZ.comp t) bound
  have smooth : Integrable (fun x => F (√β • (x-y))) Q :=
    compact_integrable (by fun_prop) bound
  have paidZ := paid_bound fee finite (.of_forall (retained W skip n))
  have cost := input_smooth_bound int bound cont meas J β est
  have h : Continuous (regularized F W skip n) :=
    (cont.comp (axesBack A).continuous).add normZ
  rw [← p.map_eq,integrable_map_measure h.measurable.aestronglyMeasurable
    p.measurable.aemeasurable,integral_map p.measurable.aemeasurable
    h.measurable.aestronglyMeasurable]
  have eq (x) : regularized F W skip n (T x) = F (√β • (x-y)) + Z (T x) := by
    unfold regularized T
    rw [axes_input]
  simp only [Function.comp_def,eq]
  refine ⟨smooth.add fee,?_⟩
  rw [integral_add smooth fee]
  linarith only [cost.2,paidZ]

theorem input_pressure [IsProbabilityMeasure Q] {H : ℝ}
    (ent : HasEntropy (inputLaw b A β Q) H) (zero : (∫ x, x ∂inputLaw b A β Q) = 0)
    (path : MassPath (regularized F W skip n)) {t : ℝ} (ht : 0 < t)
    (int : Integrable (regularized F W skip n) (inputLaw b A β Q)) :
    let P := inputLaw b A β Q
    H ≤ (∫ v, regularized F W skip n v ∂P) + t*fieldMoment P + path.logZ t := by
  intro P
  have sm := path.smooth _ ht
  have h := centered_variational sm ent zero (path.tilt t)
  have sq : Integrable (fun x => ‖x‖^2) P := ent.2.1.norm.integrable_sq
  have eq : (∫ x, massive (regularized F W skip n) t x ∂P) =
      (∫ x, regularized F W skip n x ∂P) + t*fieldMoment P := by
    unfold massive fieldMoment
    rw [integral_add int (sq.const_mul _),integral_const_mul]
  change H ≤ (∫ x, massive (regularized F W skip n) t x ∂P) + path.logZ t at h
  rwa [eq] at h

end Orient.Vib.Pinned
