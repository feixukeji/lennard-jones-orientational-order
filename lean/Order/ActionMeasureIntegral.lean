import Order.ActionMeasureMeasurable

/-! Integrate each channel on the fixed product space. The empty derivative
word bounds the absolute integral without any lower bound on the normalizer. -/
noncomputable section
open LJ Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace Orient.Evo.ActionMeasure
open Concrete Swap.Jet

variable {r : Run} {j : ℕ} {p : Period} {z : Plane} {C D : Cloud} {t M : ℝ}
  {f : Patch} {w : Cloud → ℝ}

lemma mass_one_le (hd : Disjoint C D) (f : r.labels j C) (V : Correction) :
    mass r j p t V 1 C D f.val z ≤ r.incoming j p z t (C ∪ D) [] V := by
  rw [incoming_sum]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le)
    (Finset.mem_powerset.mpr (Finset.subset_union_right : D ⊆ C ∪ D)))
  rw [Finset.union_sdiff_cancel_right hd]
  exact ENNReal.le_tsum (f := fun g : r.labels j C => mass r j p t V 1 C D g.val z) f

lemma mass_bound (inflow : r.Inflow j) (hp : r.a.radius j ≤ p.L)
    (ht : t ∈ Icc (0:ℝ) 1) (hz : z ∈ p.domain) (hx : r.sectorOK j p (C ∪ D))
    (hd : Disjoint C D) (f : r.labels j C) (hm : 0 ≤ M) (hw : ∀ Y, w Y ≤ M) :
    mass r j p t (r.U j) w C D f.val z ≤ ENNReal.ofReal M * ENNReal.ofReal (r.a.δ j) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((mass_one_le hd f _).trans (inflow p hp z hz t ht _ hx [] (by simp) (by simp))) bot_le)
  unfold mass
  rw [← integrate_const_mul _ _ _ _ ENNReal.ofReal_ne_top]
  apply integrate_mono
  intro A _
  simp only [contribution,Pi.one_apply,mul_one,← ENNReal.ofReal_mul hm]
  rw [mul_comm M]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hw _)
    (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le))

lemma term_abs (x : ChangeSample r j) :
    |actionTerm r j p t w C D f x| = actionTerm r j p t (fun Y => |w Y|) C D f x := by
  unfold actionTerm
  split
  · rw [abs_mul,abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
  exact abs_zero

lemma term_lintegral (m : Measurable (actionTerm r j p t w C D f)) (hz : z ∈ p.domain) :
    (∫⁻ x, ENNReal.ofReal (actionTerm r j p t w C D f (z,x))
      ∂reference (r.a.topBit j+1) p.domain) = mass r j p t (r.U j) w C D f z := by
  have ms : Measurable fun x => actionTerm r j p t w C D f (z,x) :=
    m.comp (measurable_prodMk_left (x := z))
  simp only [term_eq hz] at ms ⊢
  exact reference_eq (f := fun A => ENNReal.ofReal (contribution r j p t (r.U j) w C D f z A))
    ms.ennreal_ofReal

lemma term_abs_lintegral (m : Measurable (actionTerm r j p t w C D f)) :
    (∫⁻ x, ‖actionTerm r j p t w C D f x‖ₑ ∂changes r j p) =
      ∫⁻ z in p.domain, mass r j p t (r.U j) (fun Y => |w Y|) C D f z := by
  have : IsFiniteMeasure (reference (r.a.topBit j+1) p.domain) :=
    reference_finite _ p.domain_lt_top.ne
  have ma : Measurable (actionTerm r j p t (fun Y => |w Y|) C D f) := by
    rw [← funext (term_abs (r := r) (j := j) (p := p) (t := t) (C := C) (D := D) (f := f)
      (w := w))]
    exact continuous_abs.measurable.comp m
  rw [changes,lintegral_prod _ m.enorm.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem p.domain_measurable] with z hz
  simp only [Real.enorm_eq_ofReal_abs,term_abs]
  exact term_lintegral ma hz

lemma term_integrable (inflow : r.Inflow j) (hp : r.a.radius j ≤ p.L)
    (ht : t ∈ Icc (0:ℝ) 1) (hx : r.sectorOK j p (C ∪ D))
    (hd : Disjoint C D) (f : r.labels j C) (hw : ∀ Y, |w Y| ≤ M)
    (m : Measurable (actionTerm r j p t w C D f.val)) :
    Integrable (actionTerm r j p t w C D f.val) (changes r j p) := by
  have hm := (abs_nonneg _).trans (hw ∅)
  refine ⟨m.aestronglyMeasurable,?_⟩
  rw [HasFiniteIntegral,term_abs_lintegral m]
  refine lt_of_le_of_lt (b := ∫⁻ _z in p.domain, ENNReal.ofReal M * ENNReal.ofReal (r.a.δ j))
    (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_mem p.domain_measurable] with z hz
    exact mass_bound inflow hp ht hz hx hd f hm hw
  rw [lintegral_const,Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    p.domain_lt_top

lemma term_fubini (i : Integrable (actionTerm r j p t w C D f) (changes r j p)) :
    (∫ x, actionTerm r j p t w C D f x ∂changes r j p) =
      ∫ z in p.domain, ∫ x, contribution r j p t (r.U j) w C D f z (cloud x)
        ∂reference (r.a.topBit j+1) p.domain := by
  have : IsFiniteMeasure (reference (r.a.topBit j+1) p.domain) :=
    reference_finite _ p.domain_lt_top.ne
  rw [changes,integral_prod _ i]
  refine setIntegral_congr_fun p.domain_measurable fun z hz => ?_
  simp only [term_eq hz]

lemma term_integral (m : Measurable (actionTerm r j p t w C D f))
    (i : Integrable (actionTerm r j p t w C D f) (changes r j p)) (hw : ∀ X, 0 ≤ w X) :
    IntegrableOn (fun z => (mass r j p t (r.U j) w C D f z).toReal) p.domain ∧
    (∫ x, actionTerm r j p t w C D f x ∂changes r j p) =
      ∫ z in p.domain, (mass r j p t (r.U j) w C D f z).toReal := by
  have : IsFiniteMeasure (reference (r.a.topBit j+1) p.domain) :=
    reference_finite _ p.domain_lt_top.ne
  have e : EqOn (fun z => ∫ x, actionTerm r j p t w C D f (z,x)
      ∂reference (r.a.topBit j+1) p.domain)
      (fun z => (mass r j p t (r.U j) w C D f z).toReal) p.domain := by
    intro z hz
    have ms : Measurable fun x => actionTerm r j p t w C D f (z,x) :=
      m.comp (measurable_prodMk_left (x := z))
    exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => term_nonneg hw _)
      ms.aestronglyMeasurable).trans (congrArg ENNReal.toReal (term_lintegral m hz))
  unfold changes at i ⊢
  exact ⟨IntegrableOn.congr_fun i.integral_prod_left e p.domain_measurable,
    (integral_prod _ i).trans (setIntegral_congr_fun p.domain_measurable e)⟩

end Orient.Evo.ActionMeasure
