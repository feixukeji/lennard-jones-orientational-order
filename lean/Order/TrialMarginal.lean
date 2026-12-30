import Order.TrialCoupling

/-! Restricting the law first to a larger annulus has no effect on
the strip projection. The inner annulus travels to the second output. -/
noncomputable section
open LJ MeasureTheory
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

variable {r : Run} {a : Params} {U : Correction} {j n k : ℕ} {p q : Period} {ν : Channel}
  {both o t : Bool}

private instance core_borel (a : Params) (j : ℕ) : StandardBorelSpace (coreSpace a j) :=
  sample_standard _

private instance seam_borel (a : Params) (j : ℕ) (o t : Bool) :
    StandardBorelSpace (seamSpace a j o t) := by
  unfold seamSpace
  exact StandardBorelSpace.prod

private instance rest_borel (a : Params) (j n : ℕ) (both o t : Bool) :
    StandardBorelSpace (trialRest a j n both o t) := by
  unfold trialRest
  exact StandardBorelSpace.prod

private instance joint_borel (a : Params) (j n : ℕ) (both : Bool) (d : ℕ) :
    StandardBorelSpace (jointSpace a j n both d) := by
  unfold jointSpace
  exact StandardBorelSpace.prod

namespace SeamLaw

lemma read_map (L : SeamLaw r j p q ν o t) :
    L.read n = L.law.map (cut (region (r.a.R j) n) ∘ fieldRead r.a j o t) :=
  Measure.map_map (cut_meas _) (field_read_meas ..)

lemma read_smaller (L : SeamLaw r j p q ν o t) (h : n ≤ k) :
    (L.read k).map (cut (region (r.a.R j) n)) = L.read n := by
  rw [read,Measure.map_map (cut_meas _) (cut_meas _)]
  exact congrArg (Measure.map · L.fields) (funext (cut_sub (region_mono h)))

lemma project_read (L : SeamLaw r j p q ν o t) (F : Coordinates r.a j (n+1) both)
    (sub : strips (r.a.R j) (n+1) both ⊆ region (r.a.R j) k) :
    (L.read k).map F.white.project = L.fields.map F.white.project := by
  rw [read,Measure.map_map F.white.measurable (cut_meas _)]
  refine congrArg (Measure.map · L.fields) (funext fun x => congrArg F.white.coords ?_)
  exact funext fun i => ite_eq_left (sub i.property)

lemma selected (X : SeamLaw (run a U) j p q ν true false)
    (Y : SeamLaw (run a U) j p q ν false true)
    (src : ∀ᵐ z ∂X.law, initialSource (run a U) j p ν (seamRead (run a U) j p q ν true false z))
    (k : ℕ) : Selected (run a U) j p ν (pairLaws X Y k) := by
  let r := run a U
  have h : MeasurePreserving (cut (region (r.a.R j) k) ∘ fieldRead r.a j true false)
      X.law (pairLaws X Y k).source :=
    ⟨(cut_meas _).comp (field_read_meas ..),X.read_map.symm⟩
  refine @projected_support (seamSpace (run a U).a j true false) Patch _ _
    (seam_borel (run a U).a j true false) _ _ _ X.prob _ h _ ?_
  filter_upwards [src] with z hz
  obtain ⟨_,_,_,_,F,s,e⟩ := hz
  exact ⟨F,s.reg,congrArg (cut (region (a.R j) k)) e⟩

end SeamLaw

lemma read_transport {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f : α → seamSpace r.a j true both} {g : α → seamSpace r.a j (!both) true}
    {X : SeamLaw r j p q ν true both} {Z : SeamLaw r j p q ν (!both) true}
    (left : MeasurePreserving f μ X.law) (right : MeasurePreserving g μ Z.law)
    (same : ∀ᵐ z ∂μ, cut (region (r.a.R j) n) (fieldRead r.a j (!both) true (g z)) =
      cut (region (r.a.R j) n) (fieldRead r.a j true both (f z))) :
    Z.read n = X.read n := by
  rw [Z.read_map,X.read_map,← left.map_eq,← right.map_eq,
    Measure.map_map ((cut_meas _).comp (field_read_meas ..)) right.measurable,
    Measure.map_map ((cut_meas _).comp (field_read_meas ..)) left.measurable]
  exact Measure.map_congr same

lemma second_mem {e : Seam} (h : secondTarget r j n p ν both e) : e ∈ r.seams j p ν := by
  cases both <;> exact h.1

namespace TrialSplit
variable {F : Coordinates a j (n+1) both} (S : TrialSplit (run a U) j n p q ν both F)

lemma decode_mp {P : Measure (Vec F.white.dim × trialRest a j n both o t)}
    {X : SeamLaw (run a U) j p q ν o t} (eq : P = X.law.map (S.E o t)) :
    MeasurePreserving (S.E o t).symm P X.law :=
  (show MeasurePreserving (S.E o t) X.law P from ⟨(S.E o t).measurable,eq.symm⟩).symm _

lemma joint_ae {μ : Measure (jointSpace a j n both F.white.dim)}
    (prob : IsProbabilityMeasure μ) {P : Measure (Vec F.white.dim × trialRest a j n both o t)}
    {f : jointSpace a j n both F.white.dim → Vec F.white.dim × trialRest a j n both o t}
    (mp : MeasurePreserving f μ P) {A : Seam → Prop}
    (h : ∀ᵐ z ∂μ, A (S.decode o t (f z))) : ∀ᵐ z ∂P, A (S.decode o t z) :=
  projected_support mp h

end TrialSplit
end Orient.Swap.Str
