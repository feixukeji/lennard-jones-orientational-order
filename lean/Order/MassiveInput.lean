import Order.WallBill
import Order.GraphNorm

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Vib.Pinned

variable {b : Record} {p : Period} {y : b.Space} {l q c C β H : ℝ}
  {G : Net b p y l q} {F : b.Space → ℝ} {Q : Measure b.Space}
  {L : List (b.Space → ℝ≥0∞)} {A : Frames b}

theorem physical_path (bound : G.bounds true c C F) (hc : 0 < c) (hC : 0 < C)
    (W : WallList b L A β Q) (skip : Finset (Fin L.length)) (n : ℕ) :
    Nonempty (MassPath (regularized F W skip n)) := by
  obtain ⟨smooth,M,base⟩ := Net.bounded bound hc hC (axesBack A)
  simp only [Function.comp_def] at smooth base
  obtain ⟨walls,N,cost⟩ := bills_smooth W skip n
  apply has_path
  intro t ht
  refine massive_smooth (K := regularized F W skip n) (smooth.add walls)
    (M := M+N) (fun x v => ?_) ht
  unfold regularized
  rw [Mod.hess_add smooth walls,add_mul]
  have h := (mul_nonneg hc.le (G.gradient_nn true (axesBack A v))).trans (base x v).1
  exact ⟨add_nonneg h (cost x v).1,add_le_add (base x v).2 (cost x v).2⟩

lemma compact_integrable [IsProbabilityMeasure Q] {f : b.Space → ℝ} (cont : Continuous f)
    {D : ℝ} (bound : ∀ᵐ x ∂Q, ‖x‖ ≤ D) : Integrable f Q := by
  have h := cont.continuousOn.integrableOn_compact (μ := Q)
    (isCompact_closedBall (0 : b.Space) D)
  have inBall : ∀ᵐ x ∂Q, x ∈ Metric.closedBall (0 : b.Space) D :=
    bound.mono fun _ hx => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hx)
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem inBall] at h

lemma input_linear [IsProbabilityMeasure Q] (int : Integrable id Q) (J : b.Space →L[ℝ] ℝ) :
    let y := ∫ x, x ∂Q
    Integrable (fun x => J (x-y)) Q ∧ (∫ x, J (x-y) ∂Q) = 0 := by
  intro y
  have h : Integrable (fun x => x-y) Q := int.sub (integrable_const _)
  refine ⟨J.integrable_comp h,?_⟩
  rw [J.integral_comp_comm h,integral_sub (show Integrable (fun x => x) Q from int)
    (integrable_const _)]
  simp [y]

lemma input_smooth_bound [IsProbabilityMeasure Q] (int : Integrable id Q)
    {D : ℝ} (bound : ∀ᵐ x ∂Q, ‖x‖ ≤ D) (cont : Continuous F)
    {f : b.Space → ℝ} (meas : AEStronglyMeasurable f Q) (J : b.Space →L[ℝ] ℝ)
    {E : ℝ} (β : ℝ)
    (est : ∀ᵐ x ∂Q, let y := ∫ z, z ∂Q
      |f x + F (√β • (x-y)) - (f y + J (x-y))| ≤ E) :
    Integrable f Q ∧ (∫ x, f x ∂Q) + (∫ x, F (√β • (x-∫ z, z ∂Q)) ∂Q) ≤
      f (∫ z, z ∂Q) + E := by
  let y := ∫ z, z ∂Q
  let V x := F (√β • (x-y))
  let W x := f y + J (x-y)
  have iV : Integrable V Q := compact_integrable (by unfold V; fun_prop) bound
  obtain ⟨iJ,mean⟩ := input_linear int J
  have iW : Integrable W Q := (integrable_const _).add iJ
  have ig : Integrable (fun x => f x + V x - W x) Q :=
    (integrable_const E).mono' ((meas.add iV.aestronglyMeasurable).sub iW.aestronglyMeasurable)
      (est.mono fun _ h => h)
  have iF : Integrable f Q := by
    have h := (ig.add iW).sub iV
    simpa only [Pi.add_def,Pi.sub_def,sub_add_cancel,add_sub_cancel_right] using h
  have e := integral_mono_ae ig (integrable_const E) (est.mono fun x h => (abs_le.mp h).2)
  have add : Integrable (fun x => f x + V x) Q := iF.add iV
  rw [integral_sub add iW,integral_add iF iV,
    show (∫ x, W x ∂Q) = f y by
      unfold W
      rw [integral_add (integrable_const _) iJ,mean]
      simp,integral_const,probReal_univ,one_smul] at e
  exact ⟨iF,by change _ + (∫ x, V x ∂Q) ≤ f y + E; linarith only [e]⟩

end Orient.Vib.Pinned
