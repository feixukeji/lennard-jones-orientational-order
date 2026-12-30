import Orient.Thin.Deletion

/-! A tilt by `exp(number rejected)`. After the energy comparison the
integral factors into the raw partition function and a Poisson series. -/
noncomputable section
open MeasureTheory Set Filter LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin

variable {p : Period} {β μ η : ℝ}

lemma pair_mono {F G : Config × Config → ℝ≥0∞} (mf : Measurable F) (mg : Measurable G)
    (h : ∀ S T : Config, S.val ⊆ p.domain → T.val ⊆ p.domain →
      Disjoint (sites p S) (sites p T) → F (S,T) ≤ G (S,T)) :
    ∫⁻ z, F z ∂(mQ p.domain).prod (mQ p.domain) ≤ ∫⁻ z, G z ∂(mQ p.domain).prod (mQ p.domain) := by
  rw [split_integral mf,split_integral mg]
  refine ENNReal.tsum_le_tsum fun k => mul_le_mul_right (lintegral_mono_ae ?_) _
  rw [ae_restrict_iff' (measurableSet_lb _ p.measurable_domain)]
  filter_upwards [ae_injective k] with x hi hx
  have hd := mem_lb.mp hx
  refine Finset.sum_le_sum fun s _ => h (splitPair s x).1 (splitPair s x).2 ?_ ?_ ?_
  · rintro _ ⟨i,rfl⟩; exact hd i
  · rintro _ ⟨i,rfl⟩; exact hd i
  · rw [sites_left hd,sites_right hi hd]
    exact Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h').2 h

def size (p : Period) (S : Config) := (sites p S).card
def tilt (a : ℝ) (p : Period) (S : Config) := ENNReal.ofReal (Real.exp (size p S * a))

lemma tilt_meas (a : ℝ) (p : Period) : Measurable (tilt a p) :=
  (measurable_of_countable (fun k : ℕ => ENNReal.ofReal (Real.exp (k*a)))).comp
    (sites_card p measurable_id)

lemma tilt_integral (a : ℝ) (p : Period) :
    (∫⁻ T, tilt a p T ∂mQ p.domain) =
      ENNReal.ofReal (Real.exp ((volume p.domain).toReal * Real.exp a)) := by
  let v := (volume p.domain).toReal
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have hV : volume p.domain ≠ ⊤ := p.bounded_domain.measure_lt_top.ne
  have e (N : ℕ) : lI (Fin N) p.domain (tilt a p) =
      ENNReal.ofReal ((v * Real.exp a)^N) := by
    have hh : lI (Fin N) p.domain (tilt a p) =
        ∫⁻ _ in lb (Fin N) p.domain, ENNReal.ofReal (Real.exp (N*a)) := by
      refine lintegral_congr_ae ?_
      apply (ae_restrict_iff' (measurableSet_lb (Fin N) p.measurable_domain)).mpr
      filter_upwards [ae_injective N] with x hi hx
      simp only [tilt,size,sites_cf (mem_lb.mp hx),Finset.card_image_of_injective _ hi,
        Finset.card_univ,Fintype.card_fin]
    rw [hh,setLIntegral_const,lb,volume_pi_pi, Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      Real.exp_nat_mul,mul_pow, ENNReal.ofReal_mul (by positivity),mul_comm,
      ENNReal.ofReal_pow hv, ENNReal.ofReal_toReal hV]
  rw [lintegral_mQ (tilt_meas a p)]
  have h (N : ℕ) : (N.factorial : ℝ≥0∞)⁻¹ * lI (Fin N) p.domain (tilt a p) =
      ENNReal.ofReal ((v * Real.exp a)^N / N.factorial) := by
    rw [e,ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,ENNReal.div_eq_inv_mul]
  simp only [h]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
    (Real.summable_pow_div_factorial (v * Real.exp a))]
  have he : ∑' N : ℕ, (v * Real.exp a)^N / N.factorial = Real.exp (v * Real.exp a) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [he]

lemma mass_tilt (w : Window) (hr : Repels w η) (hp : 4 < p.L)
    (hb : 1 ≤ β) (hμ : μ ≤ w.hi) (hη : 0 < η) (hη' : η ≤ 1)
    (S T : Config) (hs : S.val ⊆ p.domain) (ht : T.val ⊆ p.domain)
    (hd : Disjoint (sites p S) (sites p T)) :
    mass w β μ η p (S,T) * tilt 1 p T ≤
      ENNReal.ofReal (p.weight w.m w.n β μ S) * tilt (-β) p T := by
  by_cases hh : hard η p (sites p S) = 0
  · simp [mass,chance,hh]
  by_cases hq : score η p S T = 0
  · simp [mass,chance,hq]
  have hdom : ∀ a ∈ sites p S ∪ sites p T, a ∈ p.domain := by
    intro a ha
    rcases Finset.mem_union.mp ha with h|h <;> exact (mem_sites.mp h).2
  have ha := reject_anchor hη _ rfl hq
  have he := deletion_cost w hr hp hμ hη hη' hh ha hd hdom
  rw [conf_union,conf_sites hs,conf_sites ht] at he
  have hch : chance η p (S,T) ≤ 1 := by
    rw [chance,← ENNReal.ofReal_one]
    have hsc : score η p S T ≤ 1 := (reject_bounds η p _ _ _ rfl).2
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_of_le_one_right (hard_bounds _ _ _).1 hsc).trans (hard_bounds _ _ _).2)
  refine (mul_le_mul_left (mul_le_of_le_one_right zero_le hch) _).trans ?_
  change ENNReal.ofReal (p.weight w.m w.n β μ (jn S T)) * tilt 1 p T ≤ _
  rw [tilt,tilt,p.weight_action,p.weight_action,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  unfold size
  linarith [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ β),
    mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) (sites p T).card)]

lemma volume_le_area (p : Period) : (volume p.domain).toReal ≤ p.area := by
  rw [p.domain_eq,(rotP p.angle).symm.measurePreserving.measure_preimage
    (measurableSet_fdom p.L).nullMeasurableSet]
  exact ENNReal.toReal_le_of_le_ofReal (by unfold Period.area; positivity) (volume_fdom p.pos)

theorem tilted_bound (w : Window) (hr : Repels w η) (hp : 4 < p.L)
    (hb : 1 ≤ β) (hμ : μ ≤ w.hi) (hη : 0 < η) (hη' : η ≤ 1) :
    (∫⁻ z, mass w β μ η p z * tilt 1 p z.2 ∂(mQ p.domain).prod (mQ p.domain)) ≤
      ENNReal.ofReal (Real.exp (p.area * Real.exp (-β))) * joint w β μ η p univ := by
  have hw := (p.measurable_weight (by linarith [w.hn] : 2 < w.n) w.hm β μ).ennreal_ofReal
  have mg : Measurable fun z : Config × Config =>
      ENNReal.ofReal (p.weight w.m w.n β μ z.1) * tilt (-β) p z.2 :=
    (hw.comp measurable_fst).mul ((tilt_meas _ _).comp measurable_snd)
  refine (pair_mono ((mass_meas w β μ η p).mul ((tilt_meas 1 p).comp measurable_snd)) mg
    (mass_tilt w hr hp hb hμ hη hη')).trans ?_
  rw [lintegral_prod _ mg.aemeasurable,joint_total,Period.raw,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  simp_rw [lintegral_const_mul _ (tilt_meas (-β) p),tilt_integral]
  rw [lintegral_mul_const _ hw,mul_comm]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (volume_le_area p) (Real.exp_pos _).le))) _

end Orient.Thin
