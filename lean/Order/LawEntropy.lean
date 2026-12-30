import Orient.Records

noncomputable section
open LJ Real MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec

theorem entropy_cut {b : Record} {f V : b.Space → ℝ} (mf : Measurable f) (mV : Measurable V)
    (nn : ∀ x, 0 ≤ f x) (A : ℝ)
    (bound : ∀ (Q : Measure b.Space) H, IsProbabilityMeasure Q → Integrable id Q →
      (∀ᵐ x ∂Q, 0 < f x) → Entropy (b := b) Q H → Integrable (fun x => log (f x)) Q →
      Integrable V Q → H + (∫ x, log (f x) ∂Q) ≤ A) :
    (∫⁻ x, ENNReal.ofReal (f x)) ≤ ENNReal.ofReal (exp A) := by
  let S (n : ℕ) := {x : b.Space | ‖x‖ ≤ n ∧ 0 < f x ∧ f x ≤ n ∧
    |log (f x)| ≤ n ∧ |V x| ≤ n}
  have ms (n) : MeasurableSet (S n) :=
    (measurableSet_le measurable_id.norm measurable_const).inter
      ((measurableSet_lt measurable_const mf).inter
        ((measurableSet_le mf measurable_const).inter
          ((measurableSet_le (continuous_abs.measurable.comp mf.log) measurable_const).inter
            (measurableSet_le (continuous_abs.measurable.comp mV) measurable_const))))
  have inc : Monotone S := by
    intro i j hij x hx
    have le : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
    exact ⟨hx.1.trans le,hx.2.1,hx.2.2.1.trans le,hx.2.2.2.1.trans le,hx.2.2.2.2.trans le⟩
  have cover : Function.support (fun x => ENNReal.ofReal (f x)) ⊆ ⋃ n, S n := by
    intro x hx
    have pos : 0 < f x := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hx)
    obtain ⟨n,hn⟩ := exists_nat_ge (max ‖x‖ (max (f x) (max |log (f x)| |V x|)))
    simp only [max_le_iff] at hn
    exact Set.mem_iUnion.mpr ⟨n,hn.1,pos,hn.2⟩
  rw [← setLIntegral_eq_of_support_subset cover,setLIntegral_iUnion_of_directed _ inc.directed_le]
  refine iSup_le fun n => ?_
  have sub : S n ⊆ Metric.closedBall 0 (n:ℝ) := fun x hx => by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hx.1
  have finite : volume (S n) ≠ ∞ := ((measure_mono sub).trans_lt measure_closedBall_lt_top).ne
  have int : IntegrableOn f (S n) :=
    (integrableOn_const (C := (n:ℝ)) finite).integrable.mono_nonneg mf.aestronglyMeasurable
      (.of_forall nn) ((ae_restrict_mem (ms n)).mono fun _ hx => hx.2.2.1)
  let Z := ∫ x in S n, f x
  rw [← ofReal_integral_eq_lintegral_ofReal int (.of_forall nn)]
  apply ENNReal.ofReal_le_ofReal
  change Z ≤ exp A
  by_cases hz : 0 < Z
  case neg => exact (not_lt.mp hz).trans (exp_pos A).le
  let g := (S n).indicator (fun x => f x / Z)
  have mg : Measurable g := (mf.div_const Z).indicator (ms n)
  have gn (x) : 0 ≤ g x := Set.indicator_nonneg (fun y _ => div_nonneg (nn y) hz.le) x
  have ig : Integrable g := (integrable_indicator_iff (ms n)).mpr (int.integrable.div_const Z)
  have mass : (∫ x, g x) = 1 := by
    unfold g
    rw [integral_indicator (ms n),integral_div]
    exact div_self hz.ne'
  let Q := volume.withDensity (fun x => ENNReal.ofReal (g x))
  have prob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    unfold Q
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ig (.of_forall gn),mass,ENNReal.ofReal_one]
  have supp : ∀ᵐ x ∂Q, x ∈ S n := by
    apply (ae_withDensity_iff mg.ennreal_ofReal).mpr
    refine .of_forall fun x h => ?_
    by_contra hx
    exact h (by simp [g,hx])
  have const : Integrable (fun _ => (n:ℝ)) Q := integrable_const _
  have ix : Integrable id Q :=
    const.mono' measurable_id.aestronglyMeasurable (supp.mono fun _ hx => hx.1)
  have il : Integrable (fun x => log (f x)) Q :=
    const.mono' mf.log.aestronglyMeasurable (supp.mono fun x hx => by
      rw [Real.norm_eq_abs]
      exact hx.2.2.2.1)
  have iv : Integrable V Q :=
    const.mono' mV.aestronglyMeasurable (supp.mono fun x hx => by
      rw [Real.norm_eq_abs]
      exact hx.2.2.2.2)
  have lg : (fun x => log (g x)) =ᵐ[Q] fun x => log (f x) - log Z :=
    supp.mono fun x hx => by
      simp only [g,Set.indicator_of_mem hx,Real.log_div hx.2.1.ne' hz.ne']
  have ent : Entropy (b := b) Q (log Z - ∫ x, log (f x) ∂Q) := by
    refine ⟨g,mg,gn,rfl,(il.sub (integrable_const _)).congr lg.symm,?_⟩
    rw [integral_congr_ae lg,integral_sub il (integrable_const _),integral_const,
      probReal_univ,one_smul,neg_sub]
  have cost := bound Q _ prob ix (supp.mono fun _ hx => hx.2.1) ent il iv
  rw [sub_add_cancel] at cost
  exact (log_le_iff_le_exp hz).mp cost

end Orient.Rec
