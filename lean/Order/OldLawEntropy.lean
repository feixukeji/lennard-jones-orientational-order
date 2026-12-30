import Order.SeamLaw

/-! Normalize the old prescribed seam weight on the product of field
volume and the marked core measure. -/
noncomputable section
open LJ MeasureTheory Real Filter
open scoped Classical ENNReal
namespace Orient.Swap.Str.OldLaw
open Concrete

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
  {r : Run} {b : ℝ}

lemma event_finite (nn : 0 ≤ size a j) (U : Correction) (p q : Period) (ν : Channel) :
    let r := run a U
    seamVolume r j p ν true false (seamEvent r j p q ν true false) ≠ ⊤ := by
  intro r
  let B := Metric.closedBall (0 : supplySpace (r.a.R j) true false) (size a j)
  have sub : seamEvent r j p q ν true false ⊆ B ×ˢ (Set.univ : Set (coreSpace r.a j)) := by
    intro z hz
    refine ⟨Metric.mem_closedBall.mpr ?_,Set.mem_univ _⟩
    rw [dist_zero_right]
    exact seam_size (U := U) (p := p) (q := q) (ν := ν) nn
      (trialSet_mem (o := true) (t := false) (r := r) hz)
  refine ne_top_of_le_ne_top ?_ (measure_mono sub)
  rw [seamVolume,Measure.prod_prod]
  exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne (measure_ne_top _ _)

private lemma mass_finite
    (ms : MeasurableSet (seamEvent r j p q ν true false))
    (mk : Measurable (seamCost r j p q ν true false))
    (fin : seamVolume r j p ν true false (seamEvent r j p q ν true false) ≠ ⊤)
    (lower : ∀ e, b ≤ trialCost r j p q ν e) :
    seamMass r j p q ν true false ≠ ⊤ := by
  let s := seamEvent r j p q ν true false
  let μ := seamVolume r j p ν true false
  have bound (z) : ENNReal.ofReal (weightAt r j p q ν true false z) ≤
      s.indicator (fun _ => ENNReal.ofReal (exp (-b))) z := by
    by_cases hz : z ∈ s
    · rw [weightAt,Set.indicator_of_mem hz,Set.indicator_of_mem hz]
      exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg (lower _)))
    rw [weightAt,Set.indicator_of_notMem hz,ENNReal.ofReal_zero]
    exact bot_le
  rw [← seam_mass_eq ms mk]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono (μ := μ) bound)
  rw [lintegral_indicator_const ms]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin

lemma normalize (pos : 0 < r.Zo j p ν) (le : r.Zo j p ν ≤ seamMass r j p q ν true false)
    (ms : MeasurableSet (seamEvent r j p q ν true false))
    (mk : Measurable (seamCost r j p q ν true false))
    (fin : seamVolume r j p ν true false (seamEvent r j p q ν true false) ≠ ⊤)
    (lower : ∀ e, b ≤ trialCost r j p q ν e) :
    ∃ X : SeamLaw r j p q ν true false, logZ (r.Zo j p ν) ≤ X.score ∧
      ∀ᵐ z ∂X.law, initialSource r j p ν (seamRead r j p q ν true false z) := by
  let s := seamEvent r j p q ν true false
  let μ := seamVolume r j p ν true false
  let K := seamCost r j p q ν true false
  let W := weightAt r j p q ν true false
  let Z := seamMass r j p q ν true false
  have zpos : 0 < Z := pos.trans_le le
  have zfin : Z ≠ ⊤ := mass_finite ms mk fin lower
  have zr : 0 < Z.toReal := ENNReal.toReal_pos zpos.ne' zfin
  let f := fun z => W z / Z.toReal
  have mf : Measurable f := ((mk.neg.exp).indicator ms).div_const _
  have nn (z) : 0 ≤ f z :=
    div_nonneg (Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _) zr.le
  have unit : (∫⁻ z, ENNReal.ofReal (f z) ∂μ) = 1 := by
    have eq (z) : ENNReal.ofReal (f z) = Z⁻¹ * ENNReal.ofReal (W z) := by
      unfold f
      rw [ENNReal.ofReal_div_of_pos zr,ENNReal.ofReal_toReal zfin,div_eq_mul_inv,mul_comm]
    have mass : (∫⁻ z, ENNReal.ofReal (W z) ∂μ) = Z := seam_mass_eq ms mk
    simp only [eq]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr zpos.ne'),mass]
    exact ENNReal.inv_mul_cancel zpos.ne' zfin
  have live (z) (hz : 0 < f z) : z ∈ s := by
    by_contra out
    apply hz.ne'
    unfold f W weightAt
    rw [Set.indicator_of_notMem out,zero_div]
  have support (z) (hz : 0 < f z) : z ∈ s ∧ b ≤ K z ∧ f z ≤ exp (-K z-logZ Z) := by
    refine ⟨live z hz,lower _,le_of_eq ?_⟩
    unfold f W weightAt
    rw [Set.indicator_of_mem (live z hz),logZ,exp_sub,exp_log zr]
  obtain ⟨H,ent,energy,score⟩ := source_entropy mf nn unit mk ms fin support
  have initial : ∀ᵐ z ∂Couple.weighted μ f, initialSource r j p ν
      (seamRead r j p q ν true false z) := by
    rw [Couple.weighted,ae_withDensity_iff mf.ennreal_ofReal]
    exact .of_forall fun z h => live z (ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h))
  have cmp : logZ (r.Zo j p ν) ≤ logZ Z :=
    log_le_log (ENNReal.toReal_pos pos.ne' (ne_top_of_le_ne_top zfin le))
      (ENNReal.toReal_mono zfin le)
  exact ⟨⟨_,H,ent,energy,initial.mono fun _ h => h.1⟩,cmp.trans score,initial⟩

end Orient.Swap.Str.OldLaw
