import SunHu.EvoAverage
import SunHu.Reduction

/-! §9.1. Cost of a uniformly translated enlarged observation block.
The original marginal and terminal exceptional probability are retained. -/
open LJ LJ.Local MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Evo
open Cloud

abbrev Samples (X : Type) := (Config × X) × Plane
namespace Period
variable (p : Period) {X : Type} [MeasurableSpace X] (γ : Measure (Config × X))
    [IsProbabilityMeasure γ] (o : X → Config)

def trials := γ.prod p.uniform

instance trials_prob : IsProbabilityMeasure (p.trials γ) := by unfold trials; infer_instance

def orig (a : Samples X) := p.randomize a.1.1 a.2
def final (a : Samples X) := p.randomize (o a.1.2) a.2
def changed (W : Window) (a : Samples X) := changes W (p.orig a) (p.final o a)

theorem orig_meas : Measurable (p.orig (X:=X)) :=
  by
    have e : Measurable (fun x : Samples X => (x.1.1,x.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    simpa only [orig,Function.comp_def,Function.uncurry] using! p.random_meas.comp e

theorem final_meas (m : Measurable o) : Measurable (p.final o) :=
  by
    have e : Measurable (fun x : Samples X => (o x.1.2,x.2)) :=
      (m.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
    simpa only [final,Function.comp_def,Function.uncurry] using! p.random_meas.comp e

theorem orig_law : (p.trials γ).map p.orig = p.observe γ.fst := by
  have r := Measure.map_prod_map γ p.uniform (measurable_fst (α:=Config) (β:=X))
    (measurable_id (α:=Plane))
  rw [Measure.map_id] at r
  rw [observe,Measure.fst,r,Measure.map_map p.random_meas
    (measurable_fst.prodMap measurable_id)]
  rfl

omit [IsProbabilityMeasure γ] in
theorem last_law : (p.trials γ).map (fun a => a.1.2) = γ.snd := by
  change (γ.prod p.uniform).map (Prod.snd ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_snd measurable_fst]
  exact congrArg Measure.snd (Measure.fst_prod (μ:=γ) (ν:=p.uniform))

omit [MeasurableSpace X] in
theorem edits_local (W : Window) {s : ℕ} {l : ℝ}
    (m : Metric.closedBall (0:Plane) (2*s+1.3*l) ⊆ W.carrier)
    (a : Samples X) : Edits l s (p.orig a) (p.final o a) (p.changed o W a) := by
  intro x h non
  by_contra e
  exact non ((change_mem _ _ _ _).mpr ⟨m (mem_closedBall_zero_iff.mpr h),e⟩)

omit [IsProbabilityMeasure γ] in
theorem local_cost (m : Measurable o) (W : Window) {B : ℝ} (nn : 0 ≤ B)
    (h : (∫⁻ z, (editCost p.W).d z.1 (o z.2) ∂γ) ≤ ENNReal.ofReal (p.area*B)) :
    Integrable (fun a => ((p.changed o W a).card:ℝ)) (p.trials γ) ∧
    ∫ a, ((p.changed o W a).card:ℝ) ∂p.trials γ ≤ B * volume.real W.carrier := by
  let F := fun a : Samples X => ((p.changed o W a).card:ℝ)
  have mf : Measurable F := by
    have k := (changes_meas W).comp ((p.orig_meas (X:=X)).prodMk (p.final_meas o m))
    simpa only [Function.comp_def,F,changed] using k
  have g : (∫⁻ z, ENNReal.ofReal (F z) ∂p.trials γ) ≤
      ENNReal.ofReal (B*volume.real W.carrier) := by
    apply le_trans (joint_average p (Q:=γ) W m).le
    rw [ENNReal.inv_mul_le_iff p.vol.ne' p.finite_vol]
    apply (mul_le_mul_left h _).trans
    rw [ENNReal.ofReal_mul nn,measureReal_def,ENNReal.ofReal_toReal
        (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono W.bounded)),
      ENNReal.ofReal_mul p.area_pos.le,area,measureReal_def,
      ENNReal.ofReal_toReal p.finite_vol,mul_assoc]
  have fnn (a) : 0 ≤ F a := Nat.cast_nonneg _
  have i : Integrable F (p.trials γ) := by
    refine ⟨mf.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simpa only [Real.enorm_of_nonneg (fnn _)] using g.trans_lt ENNReal.ofReal_lt_top
  rw [←ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fnn)] at g
  exact ⟨i,(ENNReal.ofReal_le_ofReal_iff (mul_nonneg nn measureReal_nonneg)).mp g⟩

end Period

def enlarged (s : ℕ) (D : ℝ) : Window :=
  ⟨Metric.closedBall 0 (D*s),measurableSet_closedBall,D*s,Set.Subset.rfl⟩

theorem area_enlarged (s : ℕ) {D : ℝ} (h : 0 ≤ D) :
    volume.real (enlarged s D).carrier = π*D^2*s^2 := by
  rw [measureReal_def,enlarged,EuclideanSpace.volume_closedBall_fin_two,ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

end SunHu.Evo

