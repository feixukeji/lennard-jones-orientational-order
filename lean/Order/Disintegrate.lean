import Order.StripChain
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! Entropy of a strip marginal. The part of a log likelihood ratio
below zero is controlled by the inverse density. This works even when
the remaining coordinates have atoms. -/
noncomputable section
open MeasureTheory InformationTheory Filter
open scoped ENNReal
namespace Orient.Swap
open Couple

variable {X A : Type} [MeasurableSpace X] [MeasurableSpace A]
  {ρ : Measure A} [IsProbabilityMeasure ρ]

private theorem normalized_density {P : Measure X} [IsProbabilityMeasure P]
    {L : Measure (X × A)} [IsProbabilityMeasure L] (h : L.map Prod.fst = P)
    (ac : L ≪ P.prod ρ) :
    ∃ f, Measurable f ∧ (∀ᵐ x ∂P, ∫⁻ y, f (x,y) ∂ρ = 1) ∧ L = attachLaw P ρ f := by
  let f := L.rnDeriv (P.prod ρ)
  have mf : Measurable f := L.measurable_rnDeriv _
  have e : (P.prod ρ).withDensity f = L := L.withDensity_rnDeriv_eq _ ac
  refine ⟨f,mf,?_,e.symm⟩
  change (fun x => ∫⁻ y, f (x,y) ∂ρ) =ᵐ[P] (1 : X → ℝ≥0∞)
  apply (withDensity_eq_iff_of_sigmaFinite mf.lintegral_prod_right'.aemeasurable
    measurable_one.aemeasurable).mp
  rw [withDensity_one]
  refine Measure.ext_of_lintegral _ fun φ m => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ mf.lintegral_prod_right' m]
  have m' : Measurable (fun z : X × A => φ z.1) := m.comp measurable_fst
  conv_rhs => rw [← h,← e,lintegral_map m measurable_fst,
    lintegral_withDensity_eq_lintegral_mul _ mf m',lintegral_prod _ (mf.mul m').aemeasurable]
  simp only [Pi.mul_apply]
  apply lintegral_congr
  intro x
  rw [lintegral_mul_const]
  fun_prop

variable {d : ℕ} {L : Measure (Vec d × A)} [IsProbabilityMeasure L] {a : ℝ}

/-- Finite joint entropy and a second moment on the strip suffice for
finite entropy of the strip and finite conditional relative entropy. -/
theorem disintegrate_entropy (h : jointEntropy ρ L a)
    (m : MemLp id 2 (L.map Prod.fst)) :
    ∃ b : ℝ, HasEntropy (L.map Prod.fst) b ∧
      klDiv L ((L.map Prod.fst).prod ρ) ≠ ∞ ∧
      ∃ f, Measurable f ∧ (∀ᵐ x ∂L.map Prod.fst, ∫⁻ y, f (x,y) ∂ρ = 1) ∧
        L = attachLaw (L.map Prod.fst) ρ f := by
  let P := L.map Prod.fst
  have mp : MeasurePreserving Prod.fst L P := ⟨measurable_fst,rfl⟩
  have ac : P ≪ volume := by
    have t := h.1.map measurable_fst
    rwa [Measure.map_fst_prod,measure_univ,one_smul] at t
  obtain ⟨p,hp⟩ := density_exists ac
  have pos : ∀ᵐ z ∂L, 0 < p z.1 := mp.quasiMeasurePreserving.ae hp.pos
  have prod_eq : P.prod ρ = (volume.prod ρ).withDensity
      (fun z => ENNReal.ofReal (p z.1)) := by
    rw [hp.eq,prod_withDensity_left hp.meas.ennreal_ofReal]
  have pm : Measurable (fun z : Vec d × A => ENNReal.ofReal (p z.1)) :=
    hp.meas.ennreal_ofReal.comp measurable_fst
  have cond : L ≪ P.prod ρ := by
    rw [prod_eq,← Measure.ae_le_iff_absolutelyContinuous]
    intro s hs
    have t : ∀ᵐ z ∂volume.prod ρ, ENNReal.ofReal (p z.1) ≠ 0 → z ∈ s :=
      (ae_withDensity_iff pm).mp hs
    filter_upwards [h.1.ae_le t,pos] with z hz hpz using hz (ENNReal.ofReal_pos.mpr hpz).ne'
  have rn : (P.prod ρ).rnDeriv (volume.prod ρ) =ᵐ[volume.prod ρ]
      fun z => ENNReal.ofReal (p z.1) := by
    rw [prod_eq]; exact Measure.rnDeriv_withDensity _ pm
  have chain : llr L (volume.prod ρ) =ᵐ[L]
      fun z => llr L (P.prod ρ) z + Real.log (p z.1) := by
    filter_upwards [h.1.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := volume.prod ρ) cond),
      h.1.ae_le rn,Measure.rnDeriv_pos cond,cond.ae_le (L.rnDeriv_lt_top (P.prod ρ)),pos]
      with z e ez hz ht hpz
    rw [llr,← e,Pi.mul_apply,ez,ENNReal.toReal_mul,ENNReal.toReal_ofReal hpz.le,
      Real.log_mul (ENNReal.toReal_pos hz.ne' ht.ne).ne' hpz.ne']
    rfl
  obtain ⟨u,_,iu,hu⟩ := log_lower hp m
  have ik : Integrable (llr L (P.prod ρ)) L := by
    refine integrable_of_le_of_le (measurable_llr _ _).aestronglyMeasurable ?_ ?_
      (Measure.integrable_toReal_rnDeriv (μ := P.prod ρ) (ν := L)).neg
      (h.2.1.sub (mp.integrable_comp_of_integrable iu))
    · filter_upwards [exp_neg_llr cond] with z e
      simp only [Pi.neg_apply]
      linarith [Real.add_one_le_exp (-llr L (P.prod ρ) z)]
    filter_upwards [chain,mp.quasiMeasurePreserving.ae hu] with z e hz
    simp only [Pi.sub_apply,Function.comp_apply]
    linarith
  have ip : Integrable (fun x => Real.log (p x)) P := by
    apply (integrable_map_measure hp.meas.log.aestronglyMeasurable
      measurable_fst.aemeasurable).mpr
    refine (h.2.1.sub ik).congr ?_
    filter_upwards [chain] with z e
    simp only [Pi.sub_apply,Function.comp_apply]
    linarith
  exact ⟨_,⟨inferInstance,m,p,hp.meas,hp.nn,hp.eq,ip,rfl⟩,klDiv_ne_top cond ik,
    normalized_density mp.map_eq cond⟩

end Orient.Swap
