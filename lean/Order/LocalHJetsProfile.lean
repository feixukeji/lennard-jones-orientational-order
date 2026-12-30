import Orient.Swap.Raw.Point
import Orient.Swap.Convolution

/-! Unit-scale profiles for the convolution and the retention cutoff.
Only these two smooth compactly supported functions are differentiated. -/
noncomputable section
open LJ Set Filter MeasureTheory Topology
open scoped Classical ContDiff
namespace Orient.Swap.Jet.LocalBound
open Concrete

def axis (i : Fin 2) : Plane := EuclideanSpace.single i (1:ℝ)
def unitMass := ∫ x, kernel 1 x

structure Size (M : ℝ) (g : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ 1 g
  compact : HasCompactSupport g
  sup : ∀ x, |g x| ≤ M
  mass : (∫ x, ‖g x‖) ≤ M * unitMass

def Shape (M : ℝ) : ℕ → (Plane → ℝ) → Prop
  | 0, g => Size M g
  | k+1, g => Size M g ∧ ∀ i : Fin 2, ∃ h : Plane → ℝ,
      (∀ x : Plane, ∀ c : ℝ, HasDerivAt (fun t : ℝ => g (x + t • (c • axis i))) (c*h x) 0) ∧
      Shape M k h

variable {k : ℕ} {M : ℝ} {g : Plane → ℝ}

lemma Shape.size (h : Shape M k g) : Size M g := by
  cases k with
  | zero => exact h
  | succ => exact h.1

lemma Shape.down (h : Shape M (k+1) g) : Shape M k g := by
  induction k generalizing g with
  | zero => exact h.1
  | succ k ih =>
    refine ⟨h.1,fun i => ?_⟩
    obtain ⟨f,d,hf⟩ := h.2 i
    exact ⟨f,d,ih hf⟩

private lemma size_event (c : ContDiff ℝ ∞ g) (s : HasCompactSupport g) :
    ∀ᶠ M : ℝ in atTop, Size M g := by
  obtain ⟨K,hK⟩ := s.exists_bound_of_continuousOn c.continuous.continuousOn
  have pos : 0 < unitMass := kernel_mass one_pos
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop (0:ℝ),
    eventually_ge_atTop ((∫ x, ‖g x‖)/unitMass)] with M h m b
  refine ⟨c.of_le (by simp),s,fun x => ?_,(div_le_iff₀ pos).mp b⟩
  by_cases e : g x = 0
  · simpa [e] using m
  rw [← Real.norm_eq_abs]
  exact (hK x (subset_tsupport g e)).trans h

private lemma shape_event (k : ℕ) (c : ContDiff ℝ ∞ g) (s : HasCompactSupport g) :
    ∀ᶠ M : ℝ in atTop, Shape M k g := by
  induction k generalizing g with
  | zero => exact size_event c s
  | succ k ih =>
    let h := fun i x => fderiv ℝ g x (axis i)
    have children : ∀ᶠ M : ℝ in atTop, ∀ i, Shape M k (h i) := by
      refine eventually_all.mpr fun i => ih ?_ (s.fderiv_apply ℝ (axis i))
      exact (c.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    filter_upwards [size_event c s,children] with M hg hc
    refine ⟨hg,fun i => ⟨h i,fun x b => ?_,hc i⟩⟩
    have path : HasDerivAt (fun t : ℝ => x + t • (b • axis i)) (b • axis i) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (b • axis i)).const_add x
    simpa only [Function.comp_def,zero_smul,add_zero,map_smul,smul_eq_mul,h] using
      ((c.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 path (by simp))

def cutoff (x : Plane) := cap 1 ‖x‖

private lemma cutoff_smooth : ContDiff ℝ ∞ cutoff := by
  have step : ContDiff ℝ ∞ (cap 1) := by
    unfold cap fall
    rw [step_smooth]
    exact (Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_const.sub contDiff_id).div_const _)
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases h : x = 0
  · subst x
    apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:Plane) one_pos] with y hy
    have b : ‖y‖ < 1 := by simpa using hy
    exact step_one (by norm_num; linarith)
  exact step.contDiffAt.comp x (contDiffAt_id.norm ℝ h)

theorem profiles :
    ∃ M : ℝ, 1 ≤ M ∧ Shape M 8 (kernel 1) ∧ Shape M 8 cutoff := by
  have c : ContDiff ℝ ∞ (kernel 1) := by
    unfold kernel
    rw [step_glue]
    have n : ContDiff ℝ ∞ (fun x : Plane => ‖x‖^2) :=
      contDiff_id.norm_sq ℝ
    exact (expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_const.sub (n.div_const _))
  have k : HasCompactSupport (kernel 1) := by
    refine (isCompact_closedBall (0:Plane) 1).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal ?_ Metric.isClosed_closedBall)
    exact fun x hx => mem_closedBall_zero_iff.mpr
      (le_of_not_gt fun b => hx (kernel_off one_pos b))
  have s : HasCompactSupport cutoff := by
    refine (isCompact_closedBall (0:Plane) 2).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal ?_ Metric.isClosed_closedBall)
    intro x hx
    exact mem_closedBall_zero_iff.mpr (by simpa using cap_support one_pos hx)
  exact ((eventually_ge_atTop (1:ℝ)).and
    ((shape_event 8 c k).and (shape_event 8 cutoff_smooth s))).exists

lemma scale_bound {X : Cloud} {G : Fun} (h : Bound X k G M) (c : ℝ) :
    Bound X k (fun u => c*G u) (|c| * M) := by
  induction k generalizing G with
  | zero =>
    rw [Bound,abs_mul]
    exact mul_le_mul_of_nonneg_left h.value (abs_nonneg _)
  | succ k ih =>
    rw [Bound] at h ⊢
    refine ⟨by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h.1 (abs_nonneg _),
      fun i hi => (h.2.1 i hi).mono fun _ a => a.const_mul c,fun i hi => ?_⟩
    refine (ih (h.2.2 i hi)).congr ?_
    filter_upwards [h.2.1 i hi] with u hu
    exact (hu.hasDerivAt.const_mul c).deriv.symm

lemma cap_bound (h : Shape M k g) (hm : 0 ≤ M) (X : Cloud) (x y : Plane) {c : ℝ}
    (hc : |c| ≤ 1) :
    Bound X k (fun u => g (y + c • (u x - x))) M := by
  induction k generalizing g with
  | zero => exact h.size.sup _
  | succ k ih =>
    have part (o : Dir) : ∃ F : Fun, Bound X k F M ∧
        ∀ u, HasDerivAt (fun t => g (y + c • (line u o t x - x))) (F u) 0 := by
      by_cases e : x = o.1
      · obtain ⟨b,db,hb⟩ := h.2 o.2
        refine ⟨fun u => c*b (y + c • (u x - x)),?_,fun u => ?_⟩
        · exact (scale_bound (ih hb) c).weaken (mul_le_of_le_one_left hm hc)
        have eq (t) : y + c • (line u o t x - x) =
            y + c • (u x - x) + t • (c • axis o.2) := by
          rw [e,line,Function.update_self,axis]
          module
        simp only [eq]
        exact db _ _
      refine ⟨fun _ => 0,(zero_bound X k).weaken hm,fun u => ?_⟩
      simp only [line,Function.update_of_ne e]
      exact hasDerivAt_const _ _
    rw [Bound]
    refine ⟨h.size.sup _,fun o _ => ?_,fun o _ => ?_⟩
    · obtain ⟨_,_,d⟩ := part o
      exact .of_forall fun u => (d u).differentiableAt
    obtain ⟨_,b,d⟩ := part o
    exact b.congr (.of_forall fun u => (d u).deriv.symm)

end Orient.Swap.Jet.LocalBound
