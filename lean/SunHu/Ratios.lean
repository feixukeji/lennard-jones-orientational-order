import SunHu.Field

/-! Exact DLR identity for the likelihood of either change of variables. -/
open LJ LJ.Local LJ.LowStatement MeasureTheory Filter Finset Real
open scoped ENNReal
noncomputable section
namespace SunHu.Cutoff

variable {r : ℝ} {n k : ℕ} {v : Plane} {p : Powers} {β μ : ℝ} {P : Measure Config}
    {W : Window}

theorem boltz_identity (hr : 0 < r) (hn : 0 < n) (s : 2*‖v‖ ≤ r*den n)
    (big : Metric.closedBall 0 (radius r n) ⊆ W.carrier) (p : Powers) (β μ : ℝ)
    (X : Config) {x : Fin k → Plane} (hx : Function.Injective x)
    (h : ∀ i, x i ∈ W.carrier) :
    LowStatement.boltz p.m p.n β μ (X.out W.carrier) x *
      ENNReal.ofReal (exp (shiftCost p W β hr hn v ((X.out W.carrier).add x))) =
    ENNReal.ofReal |∏ i, (1+slope r n v (x i))| *
      LowStatement.boltz p.m p.n β μ (X.out W.carrier) (tuple r n v x) := by
  have pos (i) : 0 < 1+slope r n v (x i) := by
    linarith [(abs_le.mp (slope_small hr hn s (x i))).1]
  have a : 0 ≤ ∏ i, (1+slope r n v (x i)) := prod_nonneg fun i _ => (pos i).le
  have g : Function.Injective (tuple r n v x) := (bijective hr hn s).1.comp hx
  have f (i) : tuple r n v x i ∈ W.carrier := (stays hr hn s big _).mpr (h i)
  rw [abs_of_nonneg a,shiftCost,deform_add hr hn v big,
    labels p W X g f,labels p W X hx h,(assembled W X h).1,
    Low.im,sum_image hx.injOn,LowStatement.boltz,LowStatement.boltz,
    ←ENNReal.ofReal_mul (exp_pos _).le,←ENNReal.ofReal_mul a]
  apply congrArg ENNReal.ofReal
  have e : ∏ i, (1+slope r n v (x i)) = exp (∑ i, log (1+slope r n v (x i))) := by
    rw [exp_sum]
    exact prod_congr rfl (fun i _ => (exp_log (pos i)).symm)
  rw [e,←exp_add,←exp_add]
  ring_nf

theorem change_dlr (g : GibbsState p.m p.n β μ P)
    (hr : 0 < r) (hn : 0 < n) (s : 2*‖v‖ ≤ r*den n)
    (big : Metric.closedBall 0 (radius r n) ⊆ W.carrier)
    {z : Plane} {L : ℝ} (hl : 0 < L) (w : W.carrier = Local.square z L)
    {C : Set Config} (m : MeasurableSet C) :
    (∫⁻ X in deform hr hn v ⁻¹' C, ENNReal.ofReal (exp (shiftCost p W β hr hn v X)) ∂P) =
      P C := by
  have ms := deform_meas hr hn s m
  have a := (shiftCost_meas p W β hr hn s).exp.ennreal_ofReal
  rw [←lintegral_indicator ms,←lintegral_indicator_one (μ:=P) m,
    g.dlr z L hl _ (a.indicator ms),g.dlr z L hl _ (measurable_one.indicator m),←w]
  apply lintegral_congr
  intro X
  congr 1
  unfold poissonInt
  congr 1
  apply tsum_congr
  intro k
  congr 1
  rw [change_sector hr hn s W.borel big (fun x : Fin k → Plane =>
    LowStatement.boltz p.m p.n β μ (X.out W.carrier) x *
    C.indicator 1 ((X.out W.carrier).add x))]
  apply lintegral_congr_ae
  rw [Filter.EventuallyEq,ae_restrict_iff' (MeasurableSet.univ_pi (fun _ => W.borel))]
  filter_upwards [Local.ae_injective k] with x hx h
  have hb : ∀ i, x i ∈ W.carrier := fun i => h i (Set.mem_univ _)
  have equiv : (X.out W.carrier).add x ∈ deform hr hn v ⁻¹' C ↔
      (X.out W.carrier).add (tuple r n v x) ∈ C := by
    rw [Set.mem_preimage,deform_add hr hn v big]
  by_cases y : (X.out W.carrier).add (tuple r n v x) ∈ C
  · rw [Set.indicator_of_mem (equiv.mpr y),Set.indicator_of_mem y,Pi.one_apply,mul_one]
    exact boltz_identity hr hn s big p β μ X hx hb
  · rw [Set.indicator_of_notMem (mt equiv.mp y),Set.indicator_of_notMem y]
    simp

theorem ratio_dlr (g : GibbsState p.m p.n β μ P)
    (hr : 0 < r) (hn : 0 < n) (s : 2*‖v‖ ≤ r*den n)
    (big : Metric.closedBall 0 (radius r n) ⊆ W.carrier)
    {z : Plane} {L : ℝ} (hl : 0 < L) (w : W.carrier = Local.square z L) :
    Ratio P hr hn v (fun X => exp (shiftCost p W β hr hn v X)) := by
  let := g.prob
  have t := change_dlr (p:=p) g hr hn s big hl w MeasurableSet.univ
  rw [Set.preimage_univ,Measure.restrict_univ,measure_univ] at t
  have i : Integrable (fun X => exp (shiftCost p W β hr hn v X)) P := by
    refine ⟨(shiftCost_meas p W β hr hn s).exp.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simpa only [Real.enorm_of_nonneg (exp_pos _).le,t] using
      (show (∫⁻ X, ENNReal.ofReal (exp (shiftCost p W β hr hn v X)) ∂P) < ⊤ by
        rw [t]; exact ENNReal.one_lt_top)
  refine ⟨i,ae_of_all _ (fun _ => exp_pos _),?_⟩
  intro C m
  have e := change_dlr (p:=p) g hr hn s big hl w m
  rw [←ofReal_integral_eq_lintegral_ofReal i.restrict
    (ae_of_all _ fun _ => (exp_pos _).le)] at e
  have h := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => (exp_pos _).le)] at h
  exact h

end SunHu.Cutoff

