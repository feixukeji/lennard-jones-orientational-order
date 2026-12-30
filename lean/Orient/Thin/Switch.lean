import Orient.Thin.Anchors
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smoothness with literal (not a.e.) periodic representatives. There is
a unique short image wherever the switch is not locally constant. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ContDiff
namespace Orient.Thin
variable {p : Period} {η : ℝ}

lemma wrap_fold (p : Period) (x : Plane) : p.wrap x = p.fold x := by
  have h : ∃ y ∈ p.domain, ∃ v, x = y + p.shift v :=
    ⟨p.fold x,p.fold_mem x,p.index x,(sub_add_cancel x _).symm⟩
  rw [Period.wrap,dite_eq_left h]
  obtain ⟨hy,v,hv⟩ := h.choose_spec
  exact (congrArg p.fold hv).trans ((p.fold_add _ _).trans (p.fold_id hy)) |>.symm

lemma d_shift (p : Period) (x y : Plane) (v : ℤ × ℤ) :
    d p (x + p.shift v) y = d p x y := by
  simp only [d,sepDist]
  conv_rhs => rw [← (Equiv.addLeft v).iInf_comp]
  refine iInf_congr fun w => ?_
  change _ = ‖x-y+p.shift (v+w)‖
  rw [p.shift_add]
  congr 1; abel

lemma d_fold (p : Period) (x y : Plane) : d p (p.fold x) y = d p x y := by
  simpa only [Period.fold,sub_add_cancel] using (d_shift p (p.fold x) y (p.index x)).symm

lemma d_short {x y : Plane} {v : ℤ × ℤ} (h : ‖x-y+p.shift v‖ < p.L/2) :
    d p x y = ‖x-y+p.shift v‖ := by
  refine le_antisymm (d_le _ _ _ _) (le_ciInf fun w => ?_)
  by_cases e : w = v
  · rw [e]
  have h' := p.shift_lower (sub_ne_zero.mpr e)
  have h1 := norm_sub_le (x-y+p.shift w) (x-y+p.shift v)
  rw [add_sub_add_left_eq_sub,← p.shift_sub] at h1
  linarith

lemma d_bound (p : Period) (x y a b : Plane) :
    d p x y ≤ d p a b + ‖(x-y)-(a-b)‖ := by
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun v => ?_
  have h := norm_le_norm_sub_add (x-y+p.shift v) (a-b+p.shift v)
  rw [add_sub_add_right_eq_sub] at h
  linarith [d_le p x y v]

lemma continuous_d (p : Period) : Continuous fun z : Plane × Plane => d p z.1 z.2 := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp
    ((continuous_fst.sub continuous_snd : Continuous fun z : Plane × Plane => z.1-z.2).continuousAt
      (x := z)) ε hε
  refine ⟨δ,hδ,fun {u} hu => ?_⟩
  have h1 := h hu
  rw [dist_eq_norm] at h1
  change ‖(u.1-u.2)-(z.1-z.2)‖ < ε at h1
  rw [Real.dist_eq,abs_lt]
  have h2 := d_bound p z.1 z.2 u.1 u.2
  rw [norm_sub_rev] at h2
  constructor <;> linarith [d_bound p u.1 u.2 z.1 z.2]

lemma step_smooth : step01 = Real.smoothTransition := by
  have he : stepFn = expNegInvGlue := by
    funext x
    by_cases h : 0 < x
    · simp [stepFn,expNegInvGlue,h,h.not_ge,neg_div]
    · simp [stepFn,expNegInvGlue,h,not_lt.mp h]
  unfold step01 Real.smoothTransition
  rw [he]

def radial (η : ℝ) (x : Plane) : ℝ := step01 ((‖x‖ - η)/η)
def periodicEdge (η : ℝ) (p : Period) (x : Plane) := edge η p x 0

lemma radial_smooth (hη : 0 < η) : ContDiff ℝ ∞ (radial η) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x = 0
  · subst x
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Plane) hη] with y hy
    rw [Metric.mem_ball,dist_zero_right] at hy
    rw [radial,step_smooth]
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.le) hη.le)
  · unfold radial
    rw [step_smooth]
    exact Real.smoothTransition.contDiffAt.comp x
      (((contDiffAt_id.norm ℝ h).sub contDiffAt_const).div_const η)

lemma periodicEdge_local (hη : 0 < η) (hp : 4*η < p.L) (x : Plane) :
    (periodicEdge η p =ᶠ[𝓝 x] fun _ => 1) ∨
    ∃ v, ‖x + p.shift v‖ < p.L/2 ∧
      periodicEdge η p =ᶠ[𝓝 x] fun y => radial η (y + p.shift v) := by
  rcases lt_or_ge (2*η) (d p x 0) with h|h
  · left
    have hc : Continuous fun y : Plane => d p y 0 :=
      (continuous_d p).comp (f := fun y : Plane => (y,0)) (continuous_id.prodMk continuous_const)
    have he : ∀ᶠ y in 𝓝 x, 2*η < d p y 0 := hc.continuousAt (lt_mem_nhds h)
    filter_upwards [he] with y hy
    exact edge_far hη (p := p) (x := y) (y := 0) hy.le
  · right
    have he : d p x 0 < p.L/2 := by linarith
    obtain ⟨v,hv⟩ := exists_lt_of_ciInf_lt (f := fun v => ‖x-0+p.shift v‖) he
    rw [sub_zero] at hv
    refine ⟨v,hv,?_⟩
    have hc : Continuous fun y => ‖y + p.shift v‖ := (continuous_id.add_const _).norm
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hv)] with y hy
    have e := d_short (p := p) (x := y) (y := 0) (v := v) (by rwa [sub_zero])
    rw [sub_zero] at e
    change step01 ((d p y 0 - η)/η) = _
    rw [e]; rfl

theorem periodicEdge_smooth (hη : 0 < η) (hp : 4*η < p.L) :
    ContDiff ℝ ∞ (periodicEdge η p) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases periodicEdge_local hη hp x with h|⟨v,_,h⟩
  · exact contDiffAt_const.congr_of_eventuallyEq h
  · exact ((radial_smooth hη).contDiffAt.comp x
      (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq h

lemma edge_sub (p : Period) (η : ℝ) (x y : Plane) :
    edge η p x y = periodicEdge η p (x-y) := by simp [edge,periodicEdge,sepDist]

theorem edge_smooth (hη : 0 < η) (hp : 4*η < p.L) :
    ContDiff ℝ ∞ (Function.uncurry (edge η p)) := by
  rw [show Function.uncurry (edge η p) = periodicEdge η p ∘ (fun z => z.1-z.2) from
    funext fun _ => edge_sub _ _ _ _]
  exact (periodicEdge_smooth hη hp).comp (contDiff_fst.sub contDiff_snd)

theorem periodicEdge_bounds (hη : 0 < η) (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ p : Period, 4*η < p.L → ∀ x, ‖iteratedFDeriv ℝ k (periodicEdge η p) x‖ ≤ C := by
  have hc : Continuous fun x => iteratedFDeriv ℝ k (radial η) x :=
    (radial_smooth hη).continuous_iteratedFDeriv (by simp)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Plane) (2*η)).exists_bound_of_continuousOn
    hc.continuousOn
  have h1 (x : Plane) : ‖iteratedFDeriv ℝ k (fun _ : Plane => (1 : ℝ)) x‖ ≤ max C 1 := by
    by_cases h : k = 0
    · subst k; simp
    rw [iteratedFDeriv_const_of_ne h]
    simp
  refine ⟨max C 1,by positivity,fun p hp x => ?_⟩
  rcases periodicEdge_local hη hp x with h|⟨v,_,h⟩
  · rw [(h.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]; exact h1 _
  rw [(h.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds,iteratedFDeriv_comp_add_right]
  rcases le_or_gt ‖x+p.shift v‖ (2*η) with hle|hlt
  · exact (hC _ (mem_closedBall_zero_iff.mpr hle)).trans (le_max_left _ _)
  have he : radial η =ᶠ[𝓝 (x+p.shift v)] fun _ => 1 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hlt)] with y hy
    rw [radial,step_smooth]
    exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hη).mpr (by linarith))
  rw [(he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
  exact h1 _

end Orient.Thin
