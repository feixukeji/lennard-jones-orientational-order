import Orient.Swap.Str.Pass

/-! Chain rule for the entropy of a strip and a finite reference on
the remaining lists. Both directions include log integrability. -/
noncomputable section
open MeasureTheory Set Filter Orient.Couple
open scoped ENNReal
namespace Orient.Swap.Str

structure FullEntropy {X : Type} [MeasurableSpace X] (μ R : Measure X) (H : ℝ) : Prop where
  prob : IsProbabilityMeasure R
  density : ∃ p : X → ℝ, Measurable p ∧ (∀ z, 0 ≤ p z) ∧
    R = μ.withDensity (fun z => ENNReal.ofReal (p z)) ∧
    Integrable (fun z => Real.log (p z)) R ∧ H = -∫ z, Real.log (p z) ∂R

variable {d : ℕ} {A : Type} [MeasurableSpace A] {a : Measure A} [IsFiniteMeasure a]
  {P : Measure (Vec d)} {R : Measure (Vec d × A)} {H h : ℝ}

namespace Fibre

def product (q : Vec d → ℝ) (f : Fibre P a) (z : Vec d × A) := q z.1*f.density z

lemma product_eq {q : Vec d → ℝ} (e : Density P q) (f : Fibre P a) :
    f.law = (volume.prod a).withDensity fun z => ENNReal.ofReal (product q f z) := by
  unfold law
  conv_lhs => lhs; lhs; rw [e.eq]
  erw [prod_withDensity_left e.meas.ennreal_ofReal,
    ← withDensity_mul _ (e.meas.ennreal_ofReal.comp measurable_fst) f.meas.ennreal_ofReal]
  exact withDensity_congr_ae (.of_forall fun z => (ENNReal.ofReal_mul (e.nn z.1)).symm)

lemma log_product {q : Vec d → ℝ} (e : Density P q) (f : Fibre P a) :
    (fun z => Real.log (product q f z)) =ᵐ[f.law] ((Real.log ∘ q) ∘ Prod.fst) + f.log := by
  filter_upwards [f.fst.quasiMeasurePreserving.ae e.pos,f.positive] with z x y
  exact Real.log_mul x.ne' y.ne'

theorem join {f : Fibre P a} (e : HasEntropy P h) (i : f.finite) :
    FullEntropy (volume.prod a) f.law (h+f.ent) := by
  obtain ⟨pr,_,q,m,n,eq,j,rfl⟩ := e
  have g : Density P q := ⟨m,n,eq⟩
  have k := f.fst.integrable_comp_of_integrable j
  refine ⟨inferInstance,product q f,(m.comp measurable_fst).mul f.meas,
    fun _ => mul_nonneg (n _) (f.nn _),product_eq g f,(k.add i).congr (log_product g f).symm,?_⟩
  erw [integral_congr_ae (log_product g f),integral_add' k i,pull f.fst m.log]
  exact (neg_add ..).symm

lemma conditional_ac {q : Vec d → ℝ} (e : Density P q)
    (m : R.map Prod.fst = P) (h : R ≪ volume.prod a) : R ≪ P.prod a := by
  have t : MeasurePreserving Prod.fst R P := ⟨measurable_fst,m⟩
  have pos := t.quasiMeasurePreserving.ae e.pos
  rw [e.eq,prod_withDensity_left e.meas.ennreal_ofReal]
  apply Measure.ae_le_iff_absolutelyContinuous.mp
  intro U hu
  change ∀ᵐ z ∂R, z ∈ U
  have hv : ∀ᵐ z ∂volume.prod a, ENNReal.ofReal (q z.1) ≠ 0 → z ∈ U :=
    (ae_withDensity_iff (e.meas.ennreal_ofReal.comp measurable_fst)).mp hu
  filter_upwards [pos,hv.filter_mono h.ae_le] with z a b
  exact b (ENNReal.ofReal_pos.mpr a).ne'

private lemma split_finite {q : Vec d → ℝ} (e : Density P q) (f : Fibre P a)
    [IsProbabilityMeasure P] (lp : MemLp id 2 P)
    (i : Integrable (((Real.log ∘ q) ∘ Prod.fst) + f.log) f.law) :
    Integrable (Real.log ∘ q) P ∧ f.finite := by
  obtain ⟨b,_,j,bnd⟩ := Couple.log_lower e lp
  obtain ⟨c,k,cnd⟩ := f.lower
  have l := f.fst.integrable_comp_of_integrable j
  have e' : Integrable ((Real.log ∘ q) ∘ Prod.fst) f.law := by
    refine (l.abs.add (i.sub k).abs).mono' ((e.meas.log.comp measurable_fst).aestronglyMeasurable) ?_
    filter_upwards [f.fst.quasiMeasurePreserving.ae bnd,cnd] with z a g
    simp only [Pi.add_apply,Pi.sub_apply,Function.comp_apply,Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> linarith [abs_nonneg (b z.1),neg_le_abs (b z.1),
      abs_nonneg (Real.log (q z.1)+f.log z-c z),le_abs_self (Real.log (q z.1)+f.log z-c z)]
  have b := (integrable_map_measure e.meas.log.aestronglyMeasurable
    f.fst.measurable.aemeasurable).mpr e'
  rw [f.fst.map_eq] at b
  exact ⟨b,by simpa only [finite,add_sub_cancel_left] using i.sub e'⟩

theorem split (full : FullEntropy (volume.prod a) R H)
    (m : R.map Prod.fst = P) (lp : MemLp id 2 P) :
    ∃ (h : ℝ) (f : Fibre P a), HasEntropy P h ∧ f.law = R ∧ f.finite ∧ H = h+f.ent := by
  have := full.prob
  have pp : IsProbabilityMeasure P := by
    rw [← m]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr ‹_›
  obtain ⟨p,mp,np,eq,i,rfl⟩ := full.density
  have ac : R ≪ volume.prod a := by rw [eq]; exact withDensity_absolutelyContinuous _ _
  have t : P ≪ volume := by
    rw [← m]
    exact (ac.map measurable_fst).trans Measure.quasiMeasurePreserving_fst.absolutelyContinuous
  obtain ⟨q,g⟩ := density_exists t
  obtain ⟨f,rfl⟩ := exists_of_ac m (conditional_ac g m ac)
  have pm : Measurable (product q f) := (g.meas.comp measurable_fst).mul f.meas
  have ae := (withDensity_eq_iff_of_sigmaFinite mp.ennreal_ofReal.aemeasurable
    pm.ennreal_ofReal.aemeasurable).mp (eq.symm.trans (product_eq g f))
  have le : (fun z => Real.log (p z)) =ᵐ[f.law] ((Real.log ∘ q) ∘ Prod.fst)+f.log := by
    refine EventuallyEq.trans ?_ (log_product g f)
    filter_upwards [ae.filter_mono ac.ae_le] with z hz
    have b := congrArg ENNReal.toReal hz
    rw [ENNReal.toReal_ofReal (np z),ENNReal.toReal_ofReal
      (show 0 ≤ product q f z from mul_nonneg (g.nn _) (f.nn _))] at b
    exact congrArg Real.log b
  obtain ⟨iq,k⟩ := split_finite g f lp (i.congr le)
  refine ⟨_,f,⟨pp,lp,q,g.meas,g.nn,g.eq,iq,rfl⟩,rfl,k,?_⟩
  rw [integral_congr_ae le,integral_add' (f.fst.integrable_comp_of_integrable iq) k,
    pull f.fst (show Measurable (Real.log ∘ q) from g.meas.log)]
  exact neg_add ..

end Fibre
end Orient.Swap.Str
