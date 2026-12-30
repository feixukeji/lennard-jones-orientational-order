import Order.TrialBase
import Orient.Swap.Str.Rechart

noncomputable section
open LJ MeasureTheory Real
open scoped Classical ENNReal
namespace Orient.Swap.Str.IdealTrial
open Concrete

variable {a : Params} {j d : ℕ} {J : ℝ}

lemma square_eq (a : Params) (j : ℕ) :
    supplied (a.R j) false true = Concrete.square (a.M j) := by
  simp [supplied,Params.M]

def label (a : Params) (j : ℕ) : Vib.Sites (a.M j) ≃ ↥(supplied (a.R j) false true) := by
  have mem (i : Vib.Sites (a.M j)) : siteLabel i ∈ supplied (a.R j) false true := by
    rw [square_eq,← labels_square]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine Equiv.ofBijective (fun i => ⟨siteLabel i,mem i⟩)
    ⟨fun _ _ h => label_injective _ (congrArg Subtype.val h),?_⟩
  rintro ⟨v,hv⟩
  rw [square_eq,← labels_square] at hv
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
  exact ⟨i,rfl⟩

def relabel (a : Params) (j : ℕ) :
    supplySpace (a.R j) false true ≃ᵐ Field (a.M j) :=
  (MeasurableEquiv.piCongrLeft (fun _ => Plane) (label a j)).symm

lemma relabel_apply (z : supplySpace (a.R j) false true) (i : Vib.Sites (a.M j)) :
    relabel a j z i = z (label a j i) :=
  Equiv.piCongrLeft_symm_apply (fun _ => Plane) (label a j) z i

lemma relabel_period (z : seamSpace a j false true) :
    relabel a j z.1 = Run.periodField (a.M j) (fieldRead a j false true z) := by
  funext i
  rw [relabel_apply]
  exact (congrFun (restrict_extend _ z.1) (label a j i)).symm

variable (T : Field (a.M j) ≃L[ℝ] Vec d)

def coords : supplySpace (a.R j) false true ≃ᵐ Vec d :=
  (relabel a j).trans T.toHomeomorph.toMeasurableEquiv

def encode (z : seamSpace a j false true) := coords T z.1

def decode (x : Vec d) : seamSpace a j false true :=
  ((coords T).symm x,emptySample (a.topBit j+1))

lemma encode_meas : Measurable (encode T) := (coords T).measurable.comp measurable_fst

lemma decode_meas : Measurable (decode T) := (coords T).symm.measurable.prodMk measurable_const

lemma encode_decode (x : Vec d) : encode T (decode T x) = x :=
  (coords T).apply_symm_apply x

lemma decode_fst (z : seamSpace a j false true) : (decode T (encode T z)).1 = z.1 :=
  (coords T).symm_apply_apply z.1

lemma back (z : seamSpace a j false true) :
    T.symm (encode T z) = Run.periodField (a.M j) (fieldRead a j false true z) :=
  (T.symm_apply_apply (relabel a j z.1)).trans (relabel_period z)

private def blank (a : Params) (j : ℕ) : Set (seamSpace a j false true) :=
  {z | z.2 = emptySample (a.topBit j+1)}

private lemma blank_meas : MeasurableSet (blank a j) :=
  measurable_snd (measurableSet_singleton _)

private lemma decode_encode (z : seamSpace a j false true) (hz : z ∈ blank a j) :
    decode T (encode T z) = z := Prod.ext (decode_fst T z) (Eq.symm hz)

variable {r : Run} {p q : Period} {ν : Channel}

private lemma empty_volume (r : Run) (j : ℕ) (p : Period) (ν : Channel) :
    seamVolume r j p ν false true =
      (volume : Measure (supplySpace (r.a.R j) false true)).map
        (fun u => (u,emptySample (r.a.topBit j+1))) := by
  simp only [seamVolume,coreVol,coreWindow,Bool.false_eq_true,↓reduceIte,empty_reference,
    Measure.prod_dirac]

private lemma blank_ae (r : Run) (j : ℕ) (p : Period) (ν : Channel) :
    ∀ᵐ z ∂seamVolume r j p ν false true, z ∈ blank r.a j := by
  rw [empty_volume]
  exact (ae_map_iff (measurable_id.prodMk measurable_const).aemeasurable blank_meas).mpr
    (.of_forall fun _ => rfl)

variable {T : Field (r.a.M j) ≃L[ℝ] Vec d}

private lemma encode_volume (p : Period) (ν : Channel)
    (vol : (volume : Measure (Field (r.a.M j))).map T = ENNReal.ofReal J • volume) :
    (seamVolume r j p ν false true).map (encode T) = ENNReal.ofReal J • volume := by
  have mp : MeasurePreserving (relabel r.a j) volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ => Plane) (label r.a j)).symm
  have embed : Measurable fun u : supplySpace (r.a.R j) false true =>
      (u,emptySample (r.a.topBit j+1)) := measurable_id.prodMk measurable_const
  rw [empty_volume,Measure.map_map (encode_meas T) embed]
  change Measure.map (T ∘ relabel r.a j) volume = _
  rw [← Measure.map_map T.continuous.measurable mp.measurable,mp.map_eq,vol]

private lemma decode_volume (p : Period) (ν : Channel) (pos : 0 < J)
    (vol : (volume : Measure (Field (r.a.M j))).map T = ENNReal.ofReal J • volume) :
    (volume : Measure (Vec d)).map (decode T) =
      ENNReal.ofReal J⁻¹ • seamVolume r j p ν false true := by
  let μ := seamVolume r j p ν false true
  have inv : (μ.map (encode T)).map (decode T) = μ := by
    rw [Measure.map_map (decode_meas T) (encode_meas T)]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [blank_ae r j p ν] with z hz
    exact decode_encode T z hz
  rw [show μ.map (encode T) = ENNReal.ofReal J • volume from encode_volume p ν vol,
    Measure.map_smul _ (decode_meas T).aemeasurable] at inv
  refine Eq.trans ?_ (congrArg (ENNReal.ofReal J⁻¹ • ·) inv)
  rw [smul_smul,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ pos.ne',
    ENNReal.ofReal_one,one_smul]

def fromModel (p : Period) (ν : Channel) (pos : 0 < J)
    (vol : (volume : Measure (Field (r.a.M j))).map T = ENNReal.ofReal J • volume)
    (P : Measure (Vec d)) : Chart volume P (seamVolume r j p ν false true) where
  src := Set.univ
  tgt := Set.univ
  f := decode T
  g := encode T
  jac := J⁻¹
  pos := inv_pos.mpr pos
  ms := MeasurableSet.univ
  mt := MeasurableSet.univ
  mf := decode_meas T
  mg := encode_meas T
  ae := .of_forall fun _ => trivial
  inv x _ := ⟨trivial,encode_decode T x⟩
  volume := by rw [Measure.restrict_univ,Measure.restrict_univ]; exact decode_volume p ν pos vol

def toModel (pos : 0 < J)
    (vol : (volume : Measure (Field (r.a.M j))).map T = ENNReal.ofReal J • volume)
    (Z : SeamLaw r j p q ν false true) :
    Chart (seamVolume r j p ν false true) Z.law (volume : Measure (Vec d)) where
  src := blank r.a j
  tgt := Set.univ
  f := encode T
  g := decode T
  jac := J
  pos := pos
  ms := blank_meas
  mt := MeasurableSet.univ
  mf := encode_meas T
  mg := decode_meas T
  ae := by
    have ac : Z.law ≪ seamVolume r j p ν false true := by
      obtain ⟨_,_,_,eq,_⟩ := Z.ent.density
      rw [eq]
      exact withDensity_absolutelyContinuous _ _
    exact ac.ae_le (blank_ae r j p ν)
  inv z hz := ⟨trivial,decode_encode T z hz⟩
  volume := by
    rw [Measure.restrict_eq_self_of_ae_mem (blank_ae r j p ν),Measure.restrict_univ]
    exact encode_volume p ν vol

end Orient.Swap.Str.IdealTrial
