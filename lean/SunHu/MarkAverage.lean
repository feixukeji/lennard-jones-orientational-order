import SunHu.Clean

/-! Exact phase average with a nonnegative covariant weight, for every
fundamental window. No measurable choice of the preferred angle is needed. -/
open LJ LJ.Local MeasureTheory Set
open scoped ENNReal Classical ComplexConjugate
noncomputable section
namespace SunHu.Rigid
open Evo

structure Weight (f : Config → Plane → ℝ) : Prop where
  nn : ∀ Y x, 0 ≤ f Y x
  measurable : Measurable (Function.uncurry f)
  shift : ∀ Y : Config, ∀ x z, f (Y.shift z) (x+z) = f Y x

def total (f : Config → Plane → ℝ) (W : Window) (X : Config) :=
  ∑ x ∈ W.points X, f X x

variable {f : Config → Plane → ℝ} (h : Weight f) (p : Evo.Period) (W : Window) (X : Config)
include h

theorem Weight.total_nn : 0 ≤ total f W X := Finset.sum_nonneg (fun _ _ => h.nn _ _)

theorem Weight.average_nn :
    (∫⁻ z, ENNReal.ofReal (total f W (p.randomize X z)) ∂p.uniform) =
     (volume p.W.carrier)⁻¹ * (volume W.carrier *
       ENNReal.ofReal (∑ x ∈ p.W.points X, f (p.extend X) x)) := by
  let F := W.carrier.indicator (1 : Plane → ℝ≥0∞)
  let w (x : Plane) := ENNReal.ofReal (f (p.extend X) x)
  have eq (Y : Config) : ENNReal.ofReal (total f W Y) =
      ∫⁻ x, F x * ENNReal.ofReal (f Y x) ∂Y.meas := by
    have e : (fun x => F x * ENNReal.ofReal (f Y x)) =
        W.carrier.indicator (fun x => ENNReal.ofReal (f Y x)) := by
      ext x
      by_cases b : x ∈ W.carrier <;> simp [F,b]
    rw [e,lintegral_indicator W.borel,Config.meas,Measure.restrict_restrict W.borel,
      Set.inter_comm,← W.coe_points,lintegral_finset,total,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => h.nn _ _)]
    simp
  have a (z) : ENNReal.ofReal (total f W (p.randomize X z)) =
      ∑ x ∈ p.W.points X, (∑' g : p.Γ, F ((g:Plane)+x+z)) * w x := by
    rw [eq,Period.randomize,Config.meas_shift,p.lift_int]
    apply Finset.sum_congr rfl
    intro x _
    rw [← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro g
    have r := h.shift (p.extend X) x g
    rw [p.periodic] at r
    rw [h.shift,add_comm (g:Plane) x,r]
  have b (x : Plane) : (∫⁻ z in p.W.carrier, ∑' g : p.Γ, F ((g:Plane)+x+z)) =
      volume W.carrier := by
    have l := p.fundamental.lintegral_eq_tsum'' (fun z => F (z+x))
    rw [lintegral_add_right_eq_self,show (∫⁻ y, F y) = volume W.carrier from
      lintegral_indicator_one W.borel] at l
    have u (g : p.Γ) : Measurable (fun z => F ((g:Plane)+x+z)) :=
      (measurable_one.indicator W.borel).comp (measurable_const.add measurable_id)
    rw [lintegral_tsum (fun g => (u _).aemeasurable),l]
    apply tsum_congr
    intro g
    apply lintegral_congr
    intro z
    change F ((g:Plane)+x+z) = F ((g:Plane)+z+x)
    rw [add_right_comm]
  rw [Period.uniform,lintegral_smul_measure,smul_eq_mul]
  simp_rw [a]
  have u (x : Plane) : Measurable (fun z => ∑' g : p.Γ, F ((g:Plane)+x+z)) :=
    Measurable.tsum fun g => (measurable_one.indicator W.borel).comp
      ((measurable_const (a:=(g:Plane)+x)).add measurable_id)
  rw [lintegral_finsetSum _ (f:=fun x z => (∑' g : p.Γ, F ((g:Plane)+x+z))*w x)
       (fun x _ => (u x).mul measurable_const),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => h.nn _ _)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,b]

theorem Weight.average :
    Integrable (fun z => total f W (p.randomize X z)) p.uniform ∧
    (∫ z, total f W (p.randomize X z) ∂p.uniform) =
      volume.real W.carrier / p.area * ∑ x ∈ p.W.points X, f (p.extend X) x := by
  have e := h.average_nn p W X
  have m : Measurable (fun z => total f W (p.randomize X z)) :=
    by
      have g : Measurable (p.randomize X) :=
        by
          have w : Measurable (fun z : Plane => (X,z)) := measurable_const.prodMk measurable_id
          simpa only [Function.comp_def,Function.uncurry] using! p.random_meas.comp w
      exact (Cutoff.rsum W (X:=fun U : Config => U) measurable_id (f:=f) h.measurable).comp g
  have i : Integrable (fun z => total f W (p.randomize X z)) p.uniform := by
    refine ⟨m.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simp_rw [Real.enorm_of_nonneg (h.total_nn W _)]
    rw [e]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr p.vol)
      (ENNReal.mul_lt_top (lt_of_le_of_lt (measure_mono W.bounded) measure_closedBall_lt_top)
        ENNReal.ofReal_lt_top)
  refine ⟨i,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ (fun _ => h.total_nn W _))] at e
  apply_fun ENNReal.toReal at e
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => h.total_nn W _),ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (Finset.sum_nonneg (fun _ _ => h.nn _ _))] at e
  rw [e,Period.area,measureReal_def,measureReal_def]
  ring

omit h
theorem error_weight (l q : ℝ) : Weight (error l q) := by
  refine ⟨fun _ _ => sq_nonneg _,?_,?_⟩
  · exact ((delta_meas l q).comp (Config.measurable_shift.comp
      (measurable_fst.prodMk measurable_snd.neg))).pow_const _
  · intro Y x z
    simp only [error,Config.shift_shift,show z+ -(x+z) = -x by abel]

theorem loss_weight (l q : ℝ) {ω : ℂ} (u : ‖ω‖ = 1) : Weight (shortfall l q ω) := by
  refine ⟨shortfall_nn u l q,?_,?_⟩
  · exact measurable_const.sub (Complex.continuous_re.measurable.comp
      ((b_meas l q).mul measurable_const))
  · intro Y x z
    simp only [shortfall,b_cov]

theorem unit_weight : Weight (fun _ _ => 1) :=
  ⟨fun _ _ => zero_le_one,measurable_const,fun _ _ _ => rfl⟩

end SunHu.Rigid
