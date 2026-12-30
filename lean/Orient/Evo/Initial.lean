import Orient.Evo.Mass
import Orient.Evo.Lift

/-! The initial coupling is well-defined and supported on legal uncoloured
sectors. Its normalization is the partition function of the original gas. -/
noncomputable section
open LJ LJ.Local LJ.Exp MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Evo
open Concrete

lemma raw_positive (p : Period) (m n β μ : ℝ) : 1 ≤ p.raw m n β μ univ := by
  let A := {S : Config | S.meas p.domain = 0}
  have ma : MeasurableSet A := measurableSet_eq_fun
    (Config.measurable_meas_set (c := id) (B := fun _ => p.domain)
      measurable_id (measurable_snd p.domain_measurable)) measurable_const
  have h (S : Config) : A.indicator (fun _ => (1:ℝ≥0∞)) S ≤ ENNReal.ofReal (p.weight m n β μ S) := by
    by_cases e : S ∈ A
    · have g : S.meas p.domain = 0 := e
      rw [S.meas_apply p.domain_measurable,Measure.count_eq_zero_iff,inter_comm] at g
      have z : p.central S = ∅ := g
      have : IsEmpty (p.central S) := ⟨fun x => by simpa [z] using x.property⟩
      have u : p.energy m n S = 0 := by simp [Period.energy]
      simp [indicator_of_mem e,Period.weight,z,u]
    simp [indicator_of_notMem e]
  rw [Period.raw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  refine le_trans ?_ (lintegral_mono h)
  rw [lintegral_mQ (measurable_const.indicator ma)]
  refine le_trans ?_ (ENNReal.le_tsum 0)
  have e (x : Fin 0 → Plane) : cf x ∈ A := by
    change (cf x).meas _ = 0
    rw [Config.meas_apply _ p.domain_measurable]
    simp [cf]
  simp only [lI,fun x => indicator_of_mem (e x) (fun _ => (1:ℝ≥0∞)),lb,
    setLIntegral_one,volume_pi_pi,Nat.factorial_zero,Nat.cast_one,inv_one,one_mul]
  simp

variable {a : Params} {U : Correction} {p : Period}

lemma thinned_separated (hu : 0 < a.η) :
    ∀ᵐ S ∂thinned a.w a.β a.μ a.η p U, distinct p a.η S := by
  rw [ae_iff,thinned,withDensity_apply _ (show MeasurableSet {S | ¬distinct p a.η S}
    from (distinct_measurable p a.η).compl)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem (distinct_measurable p a.η).compl] with S hS
  have h : ¬separated p a.η (plain S p) := mt (plain_sep p _ _).mp hS
  simp [hard_zero hu h]

lemma thinned_finite (η : 0 < a.η) (hb : 0 < a.β) (hu : a.Thin U) (hp : a.Linit ≤ p.L) :
    thinned a.w a.β a.μ a.η p U univ ≠ ⊤ := by
  obtain ⟨reg,_,op⟩ := hu.1
  have o : opBound a.η a.Linit U 1 (a.Cthin * Real.exp (-a.cthin*a.β)) false := by
    rintro (_|q) hq
    · contradiction
    exact op 1 le_rfl (by decide) q hq
  obtain ⟨K,h⟩ := smooth_upper (μ := a.μ) a.w η hb.le hp reg o
  rw [thinned,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have l : ∫⁻ _ : Config, ENNReal.ofReal (Real.exp K) ∂mQ p.domain ≠ ⊤ := by
    rw [lintegral_const,mQ_univ p.domain_lt_top.ne]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  apply ne_top_of_le_ne_top l
  apply lintegral_mono
  intro S
  by_cases s : separated p a.η (plain S p)
  · have e := (plain_card p S).ge
    have u := h _ s (fun x hx => ((plain_mem _ _ _).mp hx).1.2)
      S ((plain_sep _ _ _).mp s) e _ e
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_of_le_one_right (by unfold Period.weight; positivity)
      (hard_unit _ _ _).2).trans ?_
    rw [Period.weight,← Real.exp_add,Real.exp_le_exp]
    linarith
  simp [hard_zero η s]

def InitialLaw (a : Params) (p : Period) (J : Measure (Config × Config)) :=
  IsProbabilityMeasure J ∧
  J.map (p.lift ∘ Prod.fst) = p.gas a.w.m a.w.n a.β a.μ ∧
  (∀ᵐ z ∂J, z.2.val ⊆ z.1.val ∧ distinct p a.η z.2) ∧
  (∫⁻ z, z.1.meas p.domain - z.2.meas p.domain ∂J) ≤
    ENNReal.ofReal (a.Cthin*p.area*Real.exp (-a.cthin*a.β))

theorem initial_law {r : Run} (η : 0 < r.a.η) (hb : 0 < r.a.β)
    (hu : r.a.Thin (r.U 0)) (hp : r.a.Linit ≤ p.L) :
    InitialLaw r.a p (initial r p) := by
  let a := r.a
  let W := p.raw a.w.m a.w.n a.β a.μ
  have ex := hu.2.2 p hp
  let J := ex.choose
  have e : initial r p = (W univ)⁻¹ • J := by
    simp only [initial,ex,↓reduceDIte]; rfl
  obtain ⟨fst,snd,sub,cost⟩ := ex.choose_spec
  have eq : J univ = W univ := by
    change _ = p.raw _ _ _ _ univ
    rw [← fst,Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ]
  have fin : W univ ≠ ⊤ := by
    have g := thinned_finite η hb hu hp
    rw [← snd,Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ] at g
    rwa [← eq]
  have z : W univ ≠ 0 := (zero_lt_one.trans_le (raw_positive p _ _ _ _)).ne'
  rw [e]
  refine ⟨⟨by rw [Measure.smul_apply,smul_eq_mul,eq,ENNReal.inv_mul_cancel z fin]⟩,?_,?_,?_⟩
  · rw [← Measure.map_map p.lift_measurable measurable_fst,
      Measure.map_smul _ measurable_fst.aemeasurable]
    unfold J
    rw [fst]
    rfl
  · have d : ∀ᵐ S ∂J.map Prod.snd, distinct p a.η S := by
      unfold J
      rw [snd]
      exact thinned_separated η
    exact Measure.ae_smul_measure ((show ∀ᵐ z ∂J, z.2.val ⊆ z.1.val from sub).and
      (ae_of_ae_map measurable_snd.aemeasurable d)) _
  · rw [lintegral_smul_measure]
    refine (mul_le_mul_of_nonneg_left cost (by positivity)).trans_eq ?_
    rw [mul_left_comm,show ex.choose univ = W univ from eq,ENNReal.inv_mul_cancel z fin,mul_one]

end Orient.Evo
