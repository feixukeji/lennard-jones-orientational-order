import Order.VolumePlacement
import Orient.Thin.Window

/-! The same ordered, marked sample can be used on both periods. Restrict
before folding, keeping the full multiplicity of every colour sector. -/
noncomputable section
open LJ Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace Orient.Evo.Volume.Samples
open Concrete Swap.End Swap.Jet Thin

variable {k : ℕ} {S T : Set Plane} {p : Period} {e : Plane ≃ᵢ Plane}
  {z : Plane} {R : ℝ}

def confined (k : ℕ) (S : Set Plane) : Set (Sample k) :=
  {v | ∀ i, v.2 i ∈ S}

def push (f : Plane → Plane) (v : Sample k) : Sample k := ⟨v.1,f ∘ v.2⟩

lemma push_meas {f : Plane → Plane} (m : Measurable f) : Measurable (push (k := k) f) := by
  apply measurable_samples
  intro i
  exact (measurable_slice i).comp (measurable_pi_iff.mpr fun j => m.comp (measurable_pi_apply j))

lemma confined_meas (m : MeasurableSet S) : MeasurableSet (confined k S) := by
  refine MeasurableSpace.measurableSet_iInf.mpr fun i => ?_
  change MeasurableSet {x : Fin i.1 → Plane | ∀ j, x j ∈ S}
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun j => measurable_pi_apply j m

lemma confined_iff (v : Sample k) : v ∈ confined k S ↔ ∀ a ∈ cloud v, a.1 ∈ S := by
  constructor
  · intro h a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact h i
  exact fun h i => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

lemma restrict (k : ℕ) (m : MeasurableSet S) (sub : S ⊆ T) :
    (reference k T).restrict (confined k S) = reference k S := by
  rw [reference,Measure.restrict_sum _ (confined_meas m),reference]
  refine congrArg Measure.sum (funext fun i => ?_)
  rw [Measure.restrict_smul,Measure.restrict_map (measurable_slice _) (confined_meas m)]
  have eq : (fun x => (⟨i,x⟩ : Sample k)) ⁻¹' confined k S =
      univ.pi (fun _ : Fin i.1 => S) := by
    ext x
    change (∀ j, x j ∈ S) ↔ ∀ j ∈ (univ : Set (Fin i.1)), x j ∈ S
    simp
  have le : univ.pi (fun _ : Fin i.1 => S) ⊆ univ.pi (fun _ : Fin i.1 => T) :=
    fun _ hx j hj => sub (hx j hj)
  rw [eq,Measure.restrict_restrict_of_subset le]

lemma ae_confined (k : ℕ) (m : MeasurableSet S) :
    ∀ᵐ v ∂reference k S, ∀ a ∈ cloud v, a.1 ∈ S := by
  have h := ae_restrict_mem (μ := reference k S) (confined_meas (k := k) m)
  rw [restrict k m (Subset.refl _)] at h
  exact h.mono fun v hv => (confined_iff v).mp hv

lemma preserving {f : Plane → Plane}
    (mp : MeasurePreserving f (volume.restrict S) (volume.restrict T)) :
    MeasurePreserving (push f) (reference k S) (reference k T) := by
  have m := push_meas (k := k) mp.measurable
  refine ⟨m,?_⟩
  rw [reference,Measure.map_sum m.aemeasurable,reference]
  refine congrArg Measure.sum (funext fun i => ?_)
  have pi : MeasurePreserving (fun x : Fin i.1 → Plane => f ∘ x)
      (volume.restrict (univ.pi fun _ => S)) (volume.restrict (univ.pi fun _ => T)) := by
    rw [volume_pi,Measure.restrict_pi_pi,Measure.restrict_pi_pi]
    exact measurePreserving_pi (fun _ => volume.restrict S) (fun _ => volume.restrict T)
      (fun _ => mp)
  rw [Measure.map_smul _ m.aemeasurable,Measure.map_map m (measurable_slice i),
    ← pi.map_eq,Measure.map_map (measurable_slice i) pi.measurable]
  rfl

abbrev project (p : Period) (e : Plane ≃ᵢ Plane) (v : Sample k) :=
  push (p.wrap ∘ e) v

lemma project_cloud (p : Period) (e : Plane ≃ᵢ Plane) (v : Sample k) :
    cloud (project p e v) = down p (act e (cloud v)) := by
  rw [down_rep,act,cloud,cloud,Finset.image_image,Finset.image_image]
  rfl

lemma project_preserving (k : ℕ) (p : Period) (e : Plane ≃ᵢ Plane) (m : MeasurableSet S)
    (small : p.SmallWindow (e '' S)) :
    MeasurePreserving (project p e) (reference k S)
      ((reference k p.domain).restrict (confined k (p.fold '' (e '' S)))) := by
  have emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have mb := emb.measurableSet_image' m
  rw [restrict k (p.measurable_image mb) (by rintro _ ⟨x,_,rfl⟩; exact p.fold_mem _)]
  apply preserving
  rw [show p.wrap = p.fold from funext (wrap_fold p)]
  exact (p.preserving mb small).comp ((iso_volume e).restrict_image_emb emb S)

lemma transport (p : Period) (e : Plane ≃ᵢ Plane) (m : MeasurableSet S)
    (small : p.SmallWindow (e '' S)) {f : Sample k → ℝ}
    (hi : Integrable f (reference k p.domain)) :
    Integrable (fun v => f (project p e v)) (reference k S) ∧
    (∫ v, f (project p e v) ∂reference k S) =
      ∫ v in confined k (p.fold '' (e '' S)), f v ∂reference k p.domain := by
  have mp := project_preserving k p e m small
  have h := hi.integrableOn (s := confined k (p.fold '' (e '' S)))
  refine ⟨mp.integrable_comp_of_integrable h,?_⟩
  have meas := h.aestronglyMeasurable
  rw [← mp.map_eq] at meas ⊢
  exact (integral_map mp.measurable.aemeasurable meas).symm

lemma ball_small (e : Plane ≃ᵢ Plane) (h : 2*R < p.L) :
    p.SmallWindow (e '' Metric.closedBall z R) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [← dist_eq_norm,e.dist_eq]
  exact (dist_triangle_right x y z).trans_lt (by
    linarith [Metric.mem_closedBall.mp hx,Metric.mem_closedBall.mp hy])

lemma in_image (e : Plane ≃ᵢ Plane) {y : Plane} (dom : y ∈ p.domain)
    (near : sepDist p y (p.wrap (e z)) < R) :
    y ∈ p.fold '' (e '' Metric.closedBall z R) := by
  have eq : sepDist p y (p.wrap (e z)) = sepDist p y (e z) := by
    simpa only [p.wrap_eq dom] using p.sep_wrap y (e z)
  rw [eq] at near
  obtain ⟨v,hv⟩ := p.sep_approx near
  rw [e.image_closedBall]
  refine ⟨y+p.shift v,Metric.mem_closedBall.mpr ?_,(p.fold_add _ _).trans (p.fold_id dom)⟩
  rw [dist_eq_norm,add_sub_right_comm]
  exact hv.le

end Orient.Evo.Volume.Samples
