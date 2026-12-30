import Order.EntropySpace

noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal
namespace Orient.Swap

theorem joint_entropy_chain {d : ℕ} {A : Type} [MeasurableSpace A] {ρ : Measure A}
    [IsProbabilityMeasure ρ] {P : Measure (Vec d)} {H : ℝ} (hp : HasEntropy P H)
    {L : Measure (Vec d × A)} [IsProbabilityMeasure L] (h : L.map Prod.fst = P)
    (hk : klDiv L (P.prod ρ) ≠ ∞) :
    jointEntropy ρ L (H - (klDiv L (P.prod ρ)).toReal) := by
  obtain ⟨hP, _, p, pm, pn, pe, ip, hH⟩ := hp
  obtain ⟨ac, il⟩ := klDiv_ne_top_iff.mp hk
  have fst : MeasurePreserving Prod.fst L P := ⟨measurable_fst, h⟩
  have den : Couple.Density P p := ⟨pm, pn, pe⟩
  have prod_eq : P.prod ρ = (volume.prod ρ).withDensity
      (fun z => ENNReal.ofReal (p z.1)) := by
    rw [pe, prod_withDensity_left pm.ennreal_ofReal]
  have ac' : L ≪ volume.prod ρ := by
    apply ac.trans
    rw [prod_eq]
    exact withDensity_absolutelyContinuous _ _
  have rn : (P.prod ρ).rnDeriv (volume.prod ρ) =ᵐ[volume.prod ρ]
      fun z => ENNReal.ofReal (p z.1) := by
    rw [prod_eq]
    exact Measure.rnDeriv_withDensity _ (pm.ennreal_ofReal.comp measurable_fst)
  have chain : llr L (volume.prod ρ) =ᵐ[L]
      fun z => llr L (P.prod ρ) z + Real.log (p z.1) := by
    filter_upwards [ac'.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := volume.prod ρ) ac),
      ac'.ae_le rn, Measure.rnDeriv_pos ac, ac.ae_le (L.rnDeriv_lt_top (P.prod ρ)),
      fst.quasiMeasurePreserving.ae den.pos] with z e ez hz ht hpz
    rw [llr, ← e, Pi.mul_apply, ez, ENNReal.toReal_mul, ENNReal.toReal_ofReal hpz.le,
      Real.log_mul (ENNReal.toReal_pos hz.ne' ht.ne).ne' hpz.ne']
    rfl
  have ip' : Integrable (fun z => Real.log (p z.1)) L := fst.integrable_comp_of_integrable ip
  refine ⟨ac', (il.add ip').congr chain.symm, ?_⟩
  rw [integral_congr_ae chain, integral_add il ip',
    ← integral_map measurable_fst.aemeasurable pm.log.aestronglyMeasurable, h, hH,
    toReal_klDiv_of_measure_eq ac (by simp)]
  ring

end Orient.Swap
