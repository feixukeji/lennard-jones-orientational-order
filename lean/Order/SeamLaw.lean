import Order.PhysicalExchange
import Orient.Swap.Str.Sample

/-! All four integrals use the product of the scaled field volume and
the marked Poisson reference on the core, including the empty core. -/
noncomputable section
open LJ MeasureTheory Real
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

abbrev seamSpace (a : Params) (j : ℕ) (o t : Bool) :=
  supplySpace (a.R j) o t × coreSpace a j

def seamVolume (r : Run) (j : ℕ) (p : Period) (ν : Channel) (o t : Bool) :
    Measure (seamSpace r.a j o t) := volume.prod (coreVol r j p ν o)

instance seam_sfinite (r : Run) (j : ℕ) (p : Period) (ν : Channel) (o t : Bool) :
    SFinite (seamVolume r j p ν o t) := by unfold seamVolume; infer_instance

def seamRead (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (o t : Bool)
    (z : seamSpace r.a j o t) := outputSeam r j p q ν o t (Evo.Dyn.draw z.2)
      (extendByZero (supplied (r.a.R j) o t) z.1)

def seamCost (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (o t : Bool) :=
  trialCost r j p q ν ∘ seamRead r j p q ν o t

def seamEvent (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (o t : Bool) :=
  {z | trialSet r j p ν o t (seamRead r j p q ν o t z)}

def fieldRead (a : Params) (j : ℕ) (o t : Bool) (z : seamSpace a j o t) :=
  extendByZero (supplied (a.R j) o t) z.1

lemma field_read_meas (a : Params) (j : ℕ) (o t : Bool) :
    Measurable (fieldRead a j o t) := by
  apply Measurable.of_eval
  intro i
  by_cases m : i ∈ supplied (a.R j) o t
  · exact (show (fun z : seamSpace a j o t => fieldRead a j o t z i) =
      fun z => z.1 ⟨i,m⟩ from funext fun _ => dite_eq_left m).symm ▸
        ((measurable_pi_apply _).comp measurable_fst)
  simpa only [fieldRead,extendByZero,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_right m]
    using (measurable_const : Measurable (fun _ : seamSpace a j o t => (0:Plane)))

variable {r : Run} {a : Params} {U : Correction} {j : ℕ} {p q : Period}
  {ν : Channel} {o t : Bool}

lemma trialSet_mem {e : Seam} (h : trialSet r j p ν o t e) : e ∈ r.seams j p ν := by
  cases t
  · cases o <;> exact h.1
  exact h

lemma seam_size {z : seamSpace a j o t} (nn : 0 ≤ size a j) (h :
    seamRead (run a U) j p q ν o t z ∈ (run a U).seams j p ν) :
    ‖z.1‖ ≤ size a j := by
  refine (pi_norm_le_iff_of_nonneg nn).mpr fun i => ?_
  have le : ‖fieldRead a j o t z i‖ ≤ size a j := h.1.2.2.2.2.2.1 i i.property
  exact (congrArg norm (congrFun (restrict_extend _ z.1) i)).symm.trans_le le

def weightAt (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (o t : Bool) :=
  (seamEvent r j p q ν o t).indicator (fun z => exp (-seamCost r j p q ν o t z))

lemma seam_meas (c : End.Context a U j p q ν) (ht : a.τ ≤ 1/1000)
    (hi : (run a U).Input j) (m : Vib.Margin a ((run a U).spacing j)) (o t : Bool) :
    let r := run a U
    MeasurableSet (seamEvent r j p q ν o t) ∧ Measurable (seamCost r j p q ν o t) := by
  intro r
  obtain ⟨L,_,reg,_⟩ := (Vib.zero_input (r := r) c.valid hi j le_rfl).1
  obtain ⟨_,support,cost,initial,final⟩ := trial_meas c ht hi m reg o t
    (Evo.Dyn.draw_many.comp measurable_snd) (field_read_meas a j o t)
  refine ⟨?_,cost⟩
  cases t
  · cases o
    · exact final
    exact initial
  exact support

lemma seam_mass_eq (event : MeasurableSet (seamEvent r j p q ν o t))
    (cost : Measurable (seamCost r j p q ν o t)) :
    (∫⁻ z, ENNReal.ofReal (weightAt r j p q ν o t z) ∂seamVolume r j p ν o t) =
      seamMass r j p q ν o t := by
  have wm : Measurable (weightAt r j p q ν o t) := (cost.neg.exp).indicator event
  rw [seamVolume,lintegral_prod _ wm.ennreal_ofReal.aemeasurable]
  refine lintegral_congr fun X => lintegral_congr fun d => ?_
  let z : seamSpace r.a j o t := (X,d)
  by_cases h : z ∈ seamEvent r j p q ν o t
  · have on : trialSet r j p ν o t (seamRead r j p q ν o t z) := h
    rw [weightAt,Set.indicator_of_mem h,seamCost,Function.comp_apply,trialCost,
      ite_eq_left (trialSet_mem on),neg_neg]
    exact (ite_eq_left on).symm
  rw [weightAt,Set.indicator_of_notMem h,ENNReal.ofReal_zero]
  exact (ite_eq_right h).symm

structure SeamLaw (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (o t : Bool) where
  law : Measure (seamSpace r.a j o t)
  entropy : ℝ
  ent : FullEntropy (seamVolume r j p ν o t) law entropy
  energy : Integrable (seamCost r j p q ν o t) law
  support : ∀ᵐ z ∂law, seamRead r j p q ν o t z ∈ r.seams j p ν

namespace SeamLaw
variable (L : SeamLaw r j p q ν o t)

def score := L.entropy - ∫ z, seamCost r j p q ν o t z ∂L.law
def fields := L.law.map (fieldRead r.a j o t)
def read (n : ℕ) := L.fields.map (cut (region (r.a.R j) n))

instance prob : IsProbabilityMeasure L.law := L.ent.1
instance field_prob : IsProbabilityMeasure L.fields :=
  (Measure.isProbabilityMeasure_map_iff (field_read_meas ..).aemeasurable).mpr L.prob
instance read_prob (n : ℕ) : IsProbabilityMeasure (L.read n) :=
  (Measure.isProbabilityMeasure_map_iff (cut_meas _).aemeasurable).mpr L.field_prob

theorem bounded (L : SeamLaw (run a U) j p q ν o t) (n : ℕ) :
    BoundedOn (L.read n) (region (a.R j) n) (size a j) := by
  refine projected_support ((cut_meas _).measurePreserving L.fields) ?_
  refine projected_support ((field_read_meas _ _ _ _).measurePreserving L.law) ?_
  filter_upwards [L.support] with z hz
  intro i mi
  have h := annulus_mem.mp (Finset.mem_filter.mp mi).1
  change ‖cut (region (a.R j) n) (fieldRead a j o t z) i‖ ≤ _
  rw [cut,ite_eq_left mi]
  exact hz.1.2.2.2.2.2.1 i (in_supplied h.1 h.2)

end SeamLaw
end Orient.Swap.Str
