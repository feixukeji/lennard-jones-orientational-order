import Orient.Couple.Area
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.L2Space

/-! Entropy via pulled-back log densities. No finiteness assumption on the
entropy of the reference law, and no inversion of the endpoint maps. -/
open MeasureTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace Orient.Couple
variable {d : ℕ} {R P : Measure (Vec d)} {f : Vec d → Vec d} {c k : ℝ≥0}
  {r p : Vec d → ℝ}

lemma log_lower (hp : Density P p) (hi : MemLp id 2 P) :
    ∃ b, Measurable b ∧ Integrable b P ∧ ∀ᵐ y ∂P, b y ≤ Real.log (p y) := by
  let g := fun x : Vec d => Real.exp (-‖x‖^2)
  have hg : Integrable g := by
    apply Integrable.of_integral_ne_zero
    have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Vec d) zero_lt_one
    simp only [neg_one_mul, div_one] at h
    unfold g
    rw [h]
    positivity
  have hm := hp.meas
  have hj : Integrable (fun x => g x / p x) P := by
    rw [hp.eq, integrable_withDensity_iff_integrable_smul' hp.meas.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hp.nn _),smul_eq_mul]
    apply hg.mono_nonneg (by unfold g; fun_prop)
    · exact Eventually.of_forall fun x => mul_nonneg (hp.nn _)
        (div_nonneg (Real.exp_pos _).le (hp.nn _))
    filter_upwards with x
    rcases (hp.nn x).eq_or_lt with h|h
    · rw [← h,zero_mul]; exact (Real.exp_pos _).le
    · exact le_of_eq (mul_div_cancel₀ _ h.ne')
  refine ⟨fun y => -‖y‖^2 - g y / p y, by unfold g; fun_prop,
    hi.norm.integrable_sq.neg.sub hj, ?_⟩
  filter_upwards [hp.pos] with y hy
  have h := Real.log_le_sub_one_of_pos (div_pos (show 0 < g y from Real.exp_pos _) hy)
  rw [Real.log_div (Real.exp_pos _).ne' hy.ne',Real.log_exp] at h
  linarith

lemma integrable_between {a b c : Vec d → ℝ} (ha : Measurable a)
    (hb : Integrable b R) (hc : Integrable c R)
    (h : ∀ᵐ x ∂R, b x ≤ a x ∧ a x ≤ c x) : Integrable a R := by
  refine (hb.abs.add hc.abs).mono' ha.aestronglyMeasurable ?_
  filter_upwards [h] with x hx
  change ‖a x‖ ≤ |b x| + |c x|
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [neg_le_abs (b x),abs_nonneg (c x),hx.1],
    by linarith [le_abs_self (c x),abs_nonneg (b x),hx.2]⟩

def Input (R : Measure (Vec d)) (r f' : Vec d → ℝ) (H : ℝ) :=
  ∃ a, Integrable a R ∧ H = -∫ x, a x ∂R ∧
    ∀ᵐ x ∂R, 0 < f' x ∧ Real.log (r x) ≤ Real.log (f' x) + a x

def Output (R : Measure (Vec d)) (r : Vec d → ℝ) (f : Vec d → Vec d) :=
  ∃ a b, Measurable a ∧ Integrable b R ∧
    (∀ᵐ x ∂R, b x ≤ a x ∧ 0 < jac f x ∧ Real.log (jac f x) + a x ≤ Real.log (r x)) ∧
    (Integrable a R → HasEntropy (R.map f) (-∫ x, a x ∂R))

lemma input_of_entropy (hf : LipschitzWith c f) (hr : Density R r)
    {H : ℝ} (h : HasEntropy (R.map f) H) : Input R r (jac f) H := by
  obtain ⟨_,_,p,hm,hn,he,hi,rfl⟩ := h
  have hp : Density (R.map f) p := ⟨hm,hn,he⟩
  have hm' := hm.log
  refine ⟨fun x => Real.log (p (f x)), (integrable_map_measure hm'.aestronglyMeasurable
    hf.continuous.aemeasurable).mp hi, ?_, ?_⟩
  · rw [integral_map hf.continuous.aemeasurable hm'.aestronglyMeasurable]
  filter_upwards [hr.pos, density_le hf hr hp, ae_of_ae_map hf.continuous.aemeasurable hp.pos]
    with x hx hle hpos
  have hj : 0 < jac f x := pos_of_mul_pos_left (hx.trans_le hle) (hn _)
  refine ⟨hj, ?_⟩
  simpa only [Real.log_mul hj.ne' hpos.ne'] using Real.log_le_log hx hle

lemma output_of_injective [IsProbabilityMeasure R] (hf : LipschitzWith c f)
    (hi : AntilipschitzWith k f) (hr : Density R r) (h₂ : MemLp f 2 R) :
    Output R r f := by
  have hμ := ac_map_of_antilipschitz hi hf.continuous hr.ac
  obtain ⟨p,hp⟩ := density_exists hμ
  have hF := hf.continuous.measurable
  have hl : MemLp id 2 (R.map f) :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable hF.aemeasurable).mpr h₂
  obtain ⟨b,hb,hbi,hbl⟩ := log_lower hp hl
  have hm := hp.meas.log
  refine ⟨fun x => Real.log (p (f x)), b ∘ f, hm.comp hF,
    (integrable_map_measure hb.aestronglyMeasurable hF.aemeasurable).mp hbi, ?_, ?_⟩
  · filter_upwards [hr.pos, density_le hf hr hp,density_ge hf hi.injective hr hp,
      ae_of_ae_map hF.aemeasurable hp.pos,ae_of_ae_map hF.aemeasurable hbl]
      with x hx hle hge hy hy'
    have hj : 0 < jac f x := pos_of_mul_pos_left (hx.trans_le hle) (hp.nn _)
    refine ⟨hy',hj,?_⟩
    simpa only [Real.log_mul hj.ne' hy.ne'] using Real.log_le_log (hx.trans_le hle) hge
  · intro ha
    refine ⟨inferInstance,hl,p,hp.meas,hp.nn,hp.eq,
      (integrable_map_measure hm.aestronglyMeasurable hF.aemeasurable).mpr ha, ?_⟩
    rw [integral_map hF.aemeasurable hm.aestronglyMeasurable]

end Orient.Couple
