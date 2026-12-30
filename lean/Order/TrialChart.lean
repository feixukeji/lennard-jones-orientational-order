import Order.TrialBase

noncomputable section
open LJ MeasureTheory Real
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

variable {r : Run} {a : Params} {U : Correction} {j n : ℕ} {p q : Period} {ν : Channel}
  {both o t : Bool} {F : Coordinates r.a j (n+1) both}

-- Carry the marked core along unchanged when splitting the field coordinates.
private lemma split_with_core {X Y A D : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace D] {μ : Measure X} {v : Measure Y} {w : Measure A}
    [SFinite μ] [SFinite v] [SFinite w] (δ : Measure D) [SFinite δ]
    {c : ℝ≥0∞} (e : X ≃ᵐ Y × A) (h : μ.map e = c • v.prod w) :
    (μ.prod δ).map ((e.prodCongr (MeasurableEquiv.refl D)).trans MeasurableEquiv.prodAssoc) =
      c • v.prod (w.prod δ) := by
  change (μ.prod δ).map (MeasurableEquiv.prodAssoc ∘ Prod.map e id) = _
  rw [← Measure.map_map MeasurableEquiv.prodAssoc.measurable (e.measurable.prodMap measurable_id),
    ← Measure.map_prod_map μ δ e.measurable measurable_id, Measure.map_id, h,
    Measure.prod_smul_left, Measure.map_smul _ MeasurableEquiv.prodAssoc.measurable.aemeasurable,
    Measure.prodAssoc_prod]

theorem trial_split (F : Coordinates r.a j (n+1) both)
    (meas : ∀ o t, MeasurableSet (seamEvent r j p q ν o t) ∧
      Measurable (seamCost r j p q ν o t)) :
    Nonempty (TrialSplit r j n p q ν both F) := by
  obtain ⟨J, pos, split⟩ := strip_coordinates F
  choose e he using split
  let E (o t : Bool) :=
    ((e o t).prodCongr (MeasurableEquiv.refl (coreSpace r.a j))).trans MeasurableEquiv.prodAssoc
  refine ⟨⟨J, pos, E, ?_, ?_, fun o t => (meas o t).2, fun o t => (meas o t).1⟩⟩
  · intro o t x
    change ((e o t x.1).1, (e o t x.1).2, x.2) = _
    rw [(he o t).1]
    rfl
  exact fun o t => split_with_core (coreVol r j p ν o) (e o t) (he o t).2

namespace TrialSplit

-- Only the coordinates outside the strip are cut off. The strip and core
-- retain the full reference measures used by the original change of variables.
private def restSet (F : Coordinates a j (n+1) both) (o t : Bool) :
    Set (Vec F.white.dim × trialRest a j n both o t) :=
  Set.univ ×ˢ (Metric.closedBall 0 (size a j) ×ˢ Set.univ)

private lemma rest_meas (F : Coordinates a j (n+1) both) (o t : Bool) :
    MeasurableSet (restSet F o t) :=
  MeasurableSet.univ.prod (measurableSet_closedBall.prod MeasurableSet.univ)

private lemma system_volume (S : TrialSplit r j n p q ν both F) (o t : Bool) :
    volume.prod (S.system o t).vol =
      (volume.prod (volume.prod (coreVol r j p ν o))).restrict (restSet F o t) := by
  rw [restSet, ← Measure.prod_restrict, Measure.restrict_univ,
    ← Measure.prod_restrict, Measure.restrict_univ]
  rfl

private lemma restricted_volume (S : TrialSplit r j n p q ν both F) (o t : Bool) :
    ((seamVolume r j p ν o t).restrict (S.E o t ⁻¹' restSet F o t)).map (S.E o t) =
      ENNReal.ofReal S.J • volume.prod (S.system o t).vol := by
  rw [← MeasurableEquiv.restrict_map, S.vol, Measure.restrict_smul, S.system_volume]
  rfl

private lemma inverse_volume (S : TrialSplit r j n p q ν both F) (o t : Bool) :
    (volume.prod (S.system o t).vol).map (S.E o t).symm =
      ENNReal.ofReal S.J⁻¹ • (seamVolume r j p ν o t).restrict (S.E o t ⁻¹' restSet F o t) := by
  apply (S.E o t).map_measurableEquiv_injective
  erw [MeasurableEquiv.map_map_symm, Measure.map_smul _ (S.E o t).measurable.aemeasurable,
    S.restricted_volume, ENNReal.ofReal_inv_of_pos S.pos, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr S.pos).ne' ENNReal.ofReal_ne_top, one_smul]

private lemma other_bound {R : ℕ} {x : supplySpace R o t} {H : ℝ}
    (nn : 0 ≤ H) (h : ‖x‖ ≤ H) (k : ℕ) (both : Bool) :
    otherRead R k both o t x ∈ Metric.closedBall 0 H := by
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg nn).mpr fun i => ?_
  let v : supplied R o t := ⟨i.val, (Finset.mem_sdiff.mp i.property).1⟩
  exact (congrArg norm (congrFun (restrict_extend _ x) v)).trans_le
    ((pi_norm_le_iff_of_nonneg nn).mp h v)

theorem input {F : Coordinates a j (n+1) both} (S : TrialSplit (run a U) j n p q ν both F)
    (nn : 0 ≤ size a j) (L : SeamLaw (run a U) j p q ν o t) :
    ∃ X : Input (S.system o t) (L.fields.map F.white.project),
      X.law = L.law.map (S.E o t) ∧ X.score = L.score := by
  let E := S.E o t
  have inside : ∀ᵐ x ∂L.law, x ∈ E ⁻¹' restSet F o t := by
    filter_upwards [L.support] with x hx
    change S.E o t x ∈ restSet F o t
    rw [S.encode]
    exact ⟨Set.mem_univ _, other_bound nn (seam_size nn hx) _ _, Set.mem_univ _⟩
  let T : Chart (seamVolume (run a U) j p ν o t) L.law (volume.prod (S.system o t).vol) :=
    ⟨E ⁻¹' restSet F o t, Set.univ, E, E.symm, S.J, S.pos,
      E.measurable (rest_meas F o t), MeasurableSet.univ, E.measurable, E.symm.measurable,
      inside, fun x _ => ⟨Set.mem_univ _, E.symm_apply_apply x⟩,
      by rw [Measure.restrict_univ]; exact S.restricted_volume o t⟩
  refine Input.transformed L.ent L.energy T ?_ ?_
  · refine .of_forall fun x => ?_
    change seamCost (run a U) j p q ν o t (E.symm (E x)) - log S.J = _
    rw [E.symm_apply_apply]
  change (L.law.map E).map Prod.fst = (L.law.map (fieldRead a j o t)).map F.white.project
  erw [Measure.map_map measurable_fst E.measurable,
    Measure.map_map F.white.measurable (field_read_meas a j o t)]
  exact congrArg (fun g => L.law.map g) (funext fun x => congrArg Prod.fst (S.encode o t x))

theorem output (S : TrialSplit r j n p q ν both F)
    {P : Measure (Vec F.white.dim)} {h : ℝ} {f : Fibre P (S.system o t).vol}
    (ent : HasEntropy P h) (ff : f.finite) (i : Integrable (S.system o t).energy f.law)
    (supp : ∀ᵐ z ∂f.law, S.decode o t z ∈ r.seams j p ν) :
    ∃ Z : SeamLaw r j p q ν o t,
      Z.law = f.law.map (S.E o t).symm ∧ Z.score = value (S.system o t) h f := by
  let E := S.E o t
  have full := Fibre.join ent ff
  have := full.prob
  have ac : f.law ≪ volume.prod (S.system o t).vol := by
    obtain ⟨_, _, _, eq, _⟩ := full.density
    rw [eq]
    exact withDensity_absolutelyContinuous _ _
  have inside : ∀ᵐ z ∂volume.prod (S.system o t).vol, z ∈ restSet F o t := by
    rw [S.system_volume]
    exact ae_restrict_mem (rest_meas F o t)
  -- The inverse chart sends every point of its source into the preimage
  -- of the ball. This source has full measure for both volume and the law.
  let T : Chart (volume.prod (S.system o t).vol) f.law (seamVolume r j p ν o t) :=
    ⟨restSet F o t, E ⁻¹' restSet F o t, E.symm, E, S.J⁻¹, inv_pos.mpr S.pos,
      rest_meas F o t, E.measurable (rest_meas F o t), E.symm.measurable, E.measurable,
      inside.filter_mono ac.ae_le, fun z hz =>
        ⟨(congrArg (· ∈ restSet F o t) (E.apply_symm_apply z)).mpr hz, E.apply_symm_apply z⟩,
      ((congrArg (Measure.map E.symm) (Measure.restrict_eq_self_of_ae_mem inside)).trans
        (S.inverse_volume o t))⟩
  have adj : ∀ᵐ z ∂f.law, seamCost r j p q ν o t (T.f z) =
      (S.system o t).energy z - log T.jac := by
    refine .of_forall fun z => ?_
    change seamCost r j p q ν o t (E.symm z) =
      seamCost r j p q ν o t (E.symm z) - log S.J - log S.J⁻¹
    rw [Real.log_inv, sub_neg_eq_add, sub_add_cancel]
  obtain ⟨integrable, energy⟩ := adjusted_energy T i (S.cost o t) adj
  have supported : ∀ᵐ x ∂f.law.map E.symm, seamRead r j p q ν o t x ∈ r.seams j p ν :=
    E.symm.measurableEmbedding.ae_map_iff.mpr supp
  refine ⟨⟨_, _, change_chart full T, integrable, supported⟩, rfl, ?_⟩
  change h + f.ent - log T.jac - (∫ x, seamCost r j p q ν o t x ∂f.law.map T.f) = _
  rw [energy, sub_sub_sub_cancel_right]
  rfl

theorem counts (S : TrialSplit r j n p q ν both F) {P : Measure (Vec F.white.dim)}
    {f : Fibre P (S.system o t).vol} {Z : ℝ≥0∞}
    (supp : ∀ᵐ z ∂f.law, trialSet r j p ν o t (S.decode o t z))
    (mass : seamMass r j p q ν o t ≤ Z) : Counts (S.system o t) f Z := by
  let E := S.E o t
  let g (x) := ENNReal.ofReal (weightAt r j p q ν o t x)
  refine ⟨fun z => ENNReal.ofReal S.J * g (E.symm z), ?_, ?_⟩
  · filter_upwards [supp] with z hz
    have on : E.symm z ∈ seamEvent r j p q ν o t := hz
    change ENNReal.ofReal (exp (-(seamCost r j p q ν o t (E.symm z) - log S.J))) ≤ _
    unfold g
    rw [weightAt, Set.indicator_of_mem on, neg_sub, sub_eq_add_neg, Real.exp_add,
      Real.exp_log S.pos, ENNReal.ofReal_mul S.pos.le]
  calc
    _ = ∫⁻ z, g (E.symm z) ∂(ENNReal.ofReal S.J • volume.prod (S.system o t).vol) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_smul_measure, smul_eq_mul]
    _ = ∫⁻ x in E ⁻¹' restSet F o t, g x ∂seamVolume r j p ν o t := by
      erw [← S.restricted_volume o t, lintegral_map_equiv]
      exact lintegral_congr fun x => congrArg g (E.symm_apply_apply x)
    _ ≤ ∫⁻ x, g x ∂seamVolume r j p ν o t := setLIntegral_le_lintegral _ _
    _ = seamMass r j p q ν o t := seam_mass_eq (S.event o t) (S.cost o t)
    _ ≤ Z := mass

end TrialSplit
end Orient.Swap.Str
