import Orient.Swap.Str.Gibbs

/-! No lower bound on the old selection is needed. On a finite reference
set, any probability density bounded above by exp(-K-Z), for K bounded
below, has finite entropy and finite mean energy. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Classical
namespace Orient.Swap.Str

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem source_entropy {p K : X → ℝ} {s : Set X} {Z b : ℝ}
    (m : Measurable p) (n : ∀ x, 0 ≤ p x) (unit : (∫⁻ x, ENNReal.ofReal (p x) ∂μ) = 1)
    (mk : Measurable K) (ms : MeasurableSet s) (fin : μ s ≠ ⊤)
    (h : ∀ x, 0 < p x → x ∈ s ∧ b ≤ K x ∧ p x ≤ Real.exp (-K x-Z)) :
    let R := Couple.weighted μ p
    ∃ H, FullEntropy μ R H ∧ Integrable K R ∧ Z ≤ H-∫ x, K x ∂R := by
  intro R
  have pr : IsProbabilityMeasure R := by
    constructor
    unfold R Couple.weighted
    rw [withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact unit
  have pos : ∀ᵐ x ∂R, 0 < p x := by
    unfold R Couple.weighted
    rw [ae_withDensity_iff m.ennreal_ofReal]
    exact .of_forall fun _ a => ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr a)
  have cmp : ∀ᵐ x ∂R, -(p x)⁻¹ ≤ Real.log (p x) ∧ b ≤ K x ∧ Real.log (p x) + K x ≤ -Z := by
    filter_upwards [pos] with x hx
    obtain ⟨_,k,l⟩ := h x hx
    have g := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at g
    exact ⟨by linarith,k,by linarith [(Real.log_le_iff_le_exp hx).mpr l]⟩
  have inv : Integrable (fun x => (p x)⁻¹) R := by
    unfold R Couple.weighted
    rw [integrable_withDensity_iff_integrable_smul' m.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have ci : Integrable (s.indicator fun _ => (1:ℝ)) μ :=
      (integrable_indicator_iff ms).mpr (integrableOn_const fin)
    refine ci.mono' (by fun_prop) (.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofReal (n x),smul_eq_mul]
    rcases (n x).eq_or_lt with e|e
    · rw [← e,zero_mul,norm_zero]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
    rw [mul_inv_cancel₀ e.ne',norm_one,indicator_of_mem (h x e).1]
  have bound := ((integrable_const (|b|+|Z|)).add inv.abs)
  have il : Integrable (fun x => Real.log (p x)) R := by
    refine bound.mono' m.log.aestronglyMeasurable ?_
    filter_upwards [cmp] with x a
    change ‖Real.log (p x)‖ ≤ |b|+|Z|+|(p x)⁻¹|
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [le_abs_self ((p x)⁻¹),abs_nonneg b,abs_nonneg Z],
      by linarith [neg_le_abs b,neg_le_abs Z,abs_nonneg ((p x)⁻¹)]⟩
  have ik : Integrable K R := by
    refine bound.mono' mk.aestronglyMeasurable ?_
    filter_upwards [cmp] with x a
    change ‖K x‖ ≤ |b|+|Z|+|(p x)⁻¹|
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [neg_le_abs b,abs_nonneg Z,abs_nonneg ((p x)⁻¹)],
      by linarith [abs_nonneg b,neg_le_abs Z,le_abs_self ((p x)⁻¹)]⟩
  refine ⟨_,⟨pr,p,m,n,rfl,il,rfl⟩,ik,?_⟩
  have t := integral_mono_ae (il.add ik) (integrable_const (-Z)) (cmp.mono fun _ x => x.2.2)
  rw [integral_add' il ik,integral_const,probReal_univ,one_smul] at t
  linarith

variable {d : ℕ} {P : Measure (Vec d)} {T : System d} {R : Measure (Vec d × T.space)}
  {H : ℝ}

theorem disintegrate (h : FullEntropy (volume.prod T.vol) R H)
    (energy : Integrable T.energy R) (m : R.map Prod.fst = P) (lp : MemLp id 2 P) :
    ∃ (u : ℝ) (f : Fibre P T.vol), HasEntropy P u ∧ f.law = R ∧ f.finite ∧
      Integrable T.energy f.law ∧ H-(∫ z, T.energy z ∂R) = value T u f := by
  obtain ⟨u,f,hu,rfl,hf,rfl⟩ := Fibre.split h m lp
  exact ⟨u,f,hu,rfl,hf,energy,rfl⟩

end Orient.Swap.Str
