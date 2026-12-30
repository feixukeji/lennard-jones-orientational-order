import SunHu.Refill
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Convex.Deriv

/-! Radial wall of §2.3 on its effective domain and the flat
extension at 1/2. -/
open Real Set Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace SunHu.Wall

def core (x : ℝ) := expNegInvGlue ((x-1/2)/3)
def back (x : ℝ) := 1/(1-x)^8
def ψ (x : ℝ) := core x * back x
def extended (x : ℝ) : ℝ≥0∞ := if x < 1 then ENNReal.ofReal (ψ x) else ⊤

theorem flat {x : ℝ} (h : x ≤ 1/2) : ψ x = 0 := by
  rw [ψ,core,expNegInvGlue.zero_of_nonpos (by linarith),zero_mul]

theorem explicit {x : ℝ} (h : 1/2 < x) :
    core x = exp (-3/(x-1/2)) := by
  rw [core,expNegInvGlue,ite_eq_right (by linarith),inv_div,neg_div]

theorem smooth : ContDiffOn ℝ 3 ψ (Iio 1) := by
  have a : ContDiff ℝ 3 core := expNegInvGlue.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  exact a.contDiffOn.mul (contDiffOn_const.div
    ((contDiffOn_const.sub contDiffOn_id).pow 8)
      (fun _ e => pow_ne_zero 8 (sub_ne_zero.mpr (ne_of_gt e))))

def c₁ (x : ℝ) := core x * (3/(x-1/2)^2)
def c₂ (x : ℝ) := core x * (3*(3-2*(x-1/2))/(x-1/2)^4)
def c₃ (x : ℝ) := core x * ((27-54*(x-1/2)+18*(x-1/2)^2)/(x-1/2)^6)

theorem core_one {x : ℝ} (h : 1/2 < x) : HasDerivAt core (c₁ x) x := by
  have a := ((hasDerivAt_const x (-3:ℝ)).div ((hasDerivAt_id' x).sub_const (1/2))
    (sub_ne_zero.mpr h.ne')).exp
  apply (a.congr_deriv (g':=c₁ x) ?_).congr_of_eventuallyEq
  · filter_upwards [lt_mem_nhds h] with y hy using explicit hy
  · simp only [c₁,explicit h,Pi.div_apply];ring

theorem core_two {x : ℝ} (h : 1/2 < x) : HasDerivAt c₁ (c₂ x) x := by
  have a := (hasDerivAt_id' x).sub_const (1/2)
  have z := sub_ne_zero.mpr h.ne'
  apply ((core_one h).mul ((hasDerivAt_const x (3:ℝ)).div (a.pow 2)
    (pow_ne_zero 2 z))).congr_deriv
  unfold c₂ c₁
  norm_num
  field_simp
  ring

theorem core_three {x : ℝ} (h : 1/2 < x) : HasDerivAt c₂ (c₃ x) x := by
  have a := (hasDerivAt_id' x).sub_const (1/2)
  have z := sub_ne_zero.mpr h.ne'
  have d := ((a.const_mul 2).const_sub 3).const_mul 3
  apply ((core_one h).mul (d.div (a.pow 4) (pow_ne_zero 4 z))).congr_deriv
  unfold c₃ c₁
  norm_num
  field_simp
  ring

def b₁ (x : ℝ) := 8/(1-x)^9
def b₂ (x : ℝ) := 72/(1-x)^10
def b₃ (x : ℝ) := 720/(1-x)^11

theorem back_deriv {x : ℝ} (h : x < 1) :
    HasDerivAt back (b₁ x) x ∧ HasDerivAt b₁ (b₂ x) x ∧ HasDerivAt b₂ (b₃ x) x := by
  have a := (hasDerivAt_id' x).const_sub 1
  have z := sub_ne_zero.mpr h.ne'
  refine ⟨((hasDerivAt_const x (1:ℝ)).div (a.pow 8) (pow_ne_zero 8 z)).congr_deriv ?_,
    ((hasDerivAt_const x (8:ℝ)).div (a.pow 9) (pow_ne_zero 9 z)).congr_deriv ?_,
    ((hasDerivAt_const x (72:ℝ)).div (a.pow 10) (pow_ne_zero 10 z)).congr_deriv ?_⟩
  all_goals
    norm_num [b₁,b₂,b₃]
    field_simp <;> ring




theorem active_nonnegative {x : ℝ} (h : 1/2 < x) (u : x < 1) :
    0 ≤ deriv ψ x ∧ 0 ≤ deriv (deriv ψ) x ∧ 0 ≤ deriv (deriv (deriv ψ)) x := by
  let a := fun t => c₁ t * back t + core t * b₁ t
  let b := fun t => (c₂ t * back t + c₁ t * b₁ t) + (c₁ t * b₁ t + core t * b₂ t)
  have h1 (t : ℝ) (l : 1/2 < t) (r : t < 1) : deriv ψ t = a t :=
    ((core_one l).mul (back_deriv r).1).deriv
  have h2 (t : ℝ) (l : 1/2 < t) (r : t < 1) : deriv (deriv ψ) t = b t := by
    have e := ((core_two l).mul (back_deriv r).1).add
      ((core_one l).mul (back_deriv r).2.1)
    exact (e.congr_of_eventuallyEq (f₁:=deriv ψ) (by
      filter_upwards [lt_mem_nhds l,gt_mem_nhds r] with y hl hr using h1 y hl hr)).deriv
  obtain ⟨j₁,j₂,j₃⟩ := back_deriv u
  have e := (((core_three h).mul j₁).add ((core_two h).mul j₂)).add
    (((core_two h).mul j₂).add ((core_one h).mul j₃))
  have t := (e.congr_of_eventuallyEq (f₁:=deriv (deriv ψ)) (by
    filter_upwards [lt_mem_nhds h,gt_mem_nhds u] with y hl hr using h2 y hl hr)).deriv
  rw [t,h2 x h u,h1 x h u]
  have g : 0 < core x := by rw [explicit h]; positivity
  have i := sub_pos.mpr h
  have j := sub_pos.mpr u
  have k : 0 < 3-2*(x-1/2) := by linarith
  have m : 0 < 27-54*(x-1/2)+18*(x-1/2)^2 := by linarith [sq_nonneg (x-1/2)]
  dsimp only [a,b,c₁,c₂,c₃,back,b₁,b₂,b₃,Pi.add_apply,Pi.mul_apply]
  exact ⟨by positivity,by positivity,by positivity⟩

theorem nonnegative {x : ℝ} (h : x < 1) :
    0 ≤ deriv ψ x ∧ 0 ≤ deriv (deriv ψ) x ∧ 0 ≤ deriv (deriv (deriv ψ)) x := by
  have hd : ∀ t ∈ Ioo (1/2:ℝ) 1, 0 ≤ deriv ψ t ∧ 0 ≤ deriv (deriv ψ) t ∧
      0 ≤ deriv (deriv (deriv ψ)) t := fun _ m => active_nonnegative m.1 m.2
  rcases le_or_gt (1/2:ℝ) x with e|e
  · have c : x ∈ closure (Ioo (1/2:ℝ) 1) := by
      rw [closure_Ioo (by norm_num : (1/2:ℝ) ≠ 1)]; exact ⟨e,h.le⟩
    have a := smooth.deriv_of_isOpen isOpen_Iio (m:=2) (by norm_num)
    have b := a.deriv_of_isOpen isOpen_Iio (m:=1) (by norm_num)
    have d := b.deriv_of_isOpen isOpen_Iio (m:=0) (by norm_num)
    have inc : Ioo (1/2:ℝ) 1 ⊆ Iio 1 := fun _ z => z.2
    exact ⟨continuousWithinAt_const.closure_le c ((a.continuousOn _ h).mono inc)
      (fun t y => (hd t y).1),continuousWithinAt_const.closure_le c
        ((b.continuousOn _ h).mono inc) (fun t y => (hd t y).2.1),
      continuousWithinAt_const.closure_le c ((d.continuousOn _ h).mono inc)
        (fun t y => (hd t y).2.2)⟩
  · have a : ψ =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [gt_mem_nhds e] with t mt using flat mt.le
    simp [a.deriv.eq_of_nhds,a.deriv.deriv.eq_of_nhds,
      a.deriv.deriv.deriv.eq_of_nhds]

theorem convex : ConvexOn ℝ (Iio 1) ψ := by
  exact convexOn_of_deriv2_nonneg' (convex_Iio 1)
    (smooth.differentiableOn (by norm_num))
    ((smooth.deriv_of_isOpen isOpen_Iio (m:=2) (by norm_num)).differentiableOn (by norm_num))
    (fun _ h => (nonnegative h).2.1)

theorem curvature : MonotoneOn (deriv (deriv ψ)) (Iio 1) := by
  have a := smooth.deriv_of_isOpen isOpen_Iio (m:=2) (by norm_num)
  have b := a.deriv_of_isOpen isOpen_Iio (m:=1) (by norm_num)
  exact monotoneOn_of_deriv_nonneg (convex_Iio 1) b.continuousOn
    ((b.differentiableOn (by norm_num)).mono interior_subset)
    (fun y h => (nonnegative (show y < 1 from (show y ∈ Iio (1:ℝ) from interior_subset h))).2.2)




theorem increasing : MonotoneOn ψ (Iio 1) := by
  exact monotoneOn_of_deriv_nonneg (convex_Iio 1) smooth.continuousOn
    ((smooth.differentiableOn (by norm_num)).mono interior_subset)
    (fun y h => (nonnegative (show y < 1 from
      (show y ∈ Iio (1:ℝ) from interior_subset h))).1)

theorem radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ (Metric.ball (0:E) 1) (fun x => ψ ‖x‖) := by
  refine ⟨convex_ball _ _,?_⟩
  intro x hx y hy a b ha hb e
  have normle : ‖a • x+b • y‖ ≤ a*‖x‖+b*‖y‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  have x1 : ‖x‖ < 1 := by simpa using hx
  have y1 : ‖y‖ < 1 := by simpa using hy
  have k : a*‖x‖+b*‖y‖ ∈ Iio (1:ℝ) :=
    (convex_Iio (1:ℝ)) x1 y1 ha hb e
  apply (increasing (show ‖a • x+b • y‖ ∈ Iio (1:ℝ) from lt_of_le_of_lt normle k)
    k normle).trans
  exact convex.2 x1 y1 ha hb e

end SunHu.Wall

