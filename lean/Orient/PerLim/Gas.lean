import Orient.PerLim.Energy

/-! Finiteness and strict positivity of the partition function. -/
noncomputable section
open MeasureTheory Set Filter LJ LJ.Local LJ.Exp
open scoped ENNReal
namespace Orient.Period
variable (p : Period) {m n β : ℝ}

lemma weight_action (m n β μ : ℝ) (S : Config) :
    p.weight m n β μ S = Real.exp (-β * p.action m n μ S) := by
  unfold weight action
  congr 1; ring

lemma weight_empty (m n β μ : ℝ) : p.weight m n β μ emp = 1 := by
  rw [p.weight_action,p.action_empty,mul_zero,Real.exp_zero]

lemma lift_inn {S : Config} (h : S.val ⊆ p.domain) : (p.lift S).inn p.domain = S := by
  apply Config.ext'
  rw [Config.inn_carrier]
  ext x
  rw [mem_inter_iff,p.mem_lift]
  exact ⟨fun hx => p.fold_id hx.2 ▸ hx.1,fun hx => ⟨by rw [p.fold_id (h hx)]; exact hx,h hx⟩⟩

lemma action_cf (hp : 4 < p.L) (hn : 2 < n) (hm : n < m) (μ : ℝ)
    {N : ℕ} {x : Fin N → Plane} (hi : Function.Injective x) (hx : ∀ i, x i ∈ p.domain) :
    p.action m n μ (cf x) =
      (ham m n μ emp x + ham m n μ ((p.lift (cf x)).out p.domain) x) / 2 := by
  have e : p.fold ∘ x = x := funext fun i => p.fold_id (hx i)
  have hfi : Function.Injective (p.fold ∘ x) := e.symm ▸ hi
  have hd : Disjoint (p.lift emp).val p.domain := by rw [p.lift_empty]; simp [emp]
  have hT : (p.lift (jn emp (cf (p.fold ∘ x)))).inn p.domain = cf x := by
    rw [e,emp_jn]
    exact p.lift_inn (range_subset_iff.mpr hx)
  have h := p.action_add hp hn hm μ hi hfi hx hd hT
  simpa only [e,emp_jn,p.lift_empty,p.action_empty,zero_add] using h

theorem raw_finite (hp : 4 < p.L) (hn : 2 < n) (hm : n < m) (hb : 0 < β) (μ : ℝ) :
    p.raw m n β μ univ ≠ ⊤ := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp p.bounded_domain
  obtain ⟨j,hj⟩ := exists_nat_ge r
  obtain ⟨B,C,_,_,h⟩ := PerLim.ham_lower hn hm μ j
  have hv : mQ p.domain univ ≠ ⊤ := by
    rw [mQ_univ p.bounded_domain.measure_lt_top.ne]
    exact ENNReal.ofReal_ne_top
  have hw := (p.measurable_weight hn hm β μ).ennreal_ofReal
  rw [raw,withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.ofReal_ne_top (r := Real.exp (β*C))) hv) ?_
  rw [← lintegral_const]
  refine lintegral_mQ_mono p.measurable_domain hw measurable_const fun N x hi hx => ?_
  have hx' := fun i => ball_subset_box hj (hr (hx i))
  have h1 := h hi hx' (ξ := emp) (t := 0) ENNReal.zero_ne_top (by
    have e : Tf n emp 0 = 0 := by
      unfold Tf cnt
      simp [emp,Config.meas]
    rw [e]; exact zero_le)
  have h2 := h hi hx' (ξ := (p.lift (cf x)).out p.domain) (t := 0) ENNReal.zero_ne_top (by
    have hl := p.lift_tf_le hp (cf x) n 0
    rw [p.cf_count hi hx] at hl
    rw [zero_add]
    exact (Tf_mono n sdiff_subset 0).trans hl)
  simp only [ENNReal.toReal_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at h1 h2
  rw [p.weight_action,p.action_cf hp hn hm μ hi hx]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  linarith [mul_le_mul_of_nonneg_left h1 hb.le,mul_le_mul_of_nonneg_left h2 hb.le]

theorem raw_ne_zero (hn : 2 < n) (hm : n < m) (β μ : ℝ) :
    p.raw m n β μ univ ≠ 0 := by
  rw [raw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have h := PerLim.vacuum_le (p.measurable_weight hn hm β μ).ennreal_ofReal p.domain
  rw [p.weight_empty, ENNReal.ofReal_one] at h
  exact (one_pos.trans_le h).ne'

theorem gas_prob (hp : 4 < p.L) (hn : 2 < n) (hm : n < m) (hb : 0 < β) (μ : ℝ) :
    IsProbabilityMeasure (p.gas m n β μ) := by
  constructor
  unfold gas
  rw [Measure.map_apply p.measurable_lift MeasurableSet.univ,preimage_univ,
    Measure.smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (p.raw_ne_zero hn hm β μ) (p.raw_finite hp hn hm hb μ)

theorem gas_tf (hp : 4 < p.L) (hn : 2 < n) (m β μ : ℝ) (r : ℤ × ℤ) :
    ∀ᵐ S ∂p.gas m n β μ, Tf n S r ≠ ⊤ := by
  unfold gas
  apply ae_map_iff p.measurable_lift.aemeasurable
    ((measurable_Tf n r) (measurableSet_singleton ⊤).compl) |>.mpr
  exact Eventually.of_forall fun S => p.lift_tf hp S hn r

lemma gas_integral (hn : 2 < n) (hm : n < m) (β μ : ℝ)
    {f : Config → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ S, f S ∂p.gas m n β μ =
      (p.raw m n β μ univ)⁻¹ *
        ∫⁻ T, ENNReal.ofReal (p.weight m n β μ T) * f (p.lift T) ∂mQ p.domain := by
  unfold gas
  rw [lintegral_map hf p.measurable_lift,lintegral_smul_measure]
  exact congrArg _ (lintegral_withDensity_eq_lintegral_mul _
    (p.measurable_weight hn hm β μ).ennreal_ofReal (hf.comp p.measurable_lift))

end Orient.Period
