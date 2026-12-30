import Order.SectorPartialsNorm
import Orient.Thin.Mixed
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Coordinate differentiation of an integral on an open set. The
integrand and the proposed integral are only related on this set. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.MixedIntegral
open Concrete SectorPartials

variable {k n : ℕ} {s : Set (Sector k)} {y : Sector k} {M : ℝ}
  {α : Type} [MeasurableSpace α] {μ : Measure α}
  {F : α → Sector k → ℝ} {g : Sector k → ℝ}

structure Family (μ : Measure α) (s : Set (Sector k)) (M : ℝ) (n : ℕ)
    (F : α → Sector k → ℝ) (g : Sector k → ℝ) : Prop where
  meas : ∀ y ∈ s, Measurable fun a => F a y
  data : ∀ a y, y ∈ s → Data M y n (F a)
  eq : ∀ y ∈ s, g y = ∫ a, F a y ∂μ

lemma value {f : Sector k → ℝ} (h : Data M y n f) : |f y| ≤ M := by
  cases n <;> exact h.1

lemma near (hs : IsOpen s) (hy : y ∈ s) (i : Axis k) :
    ∀ᶠ t in 𝓝 (0:ℝ), line y i.1 i.2 t ∈ s := by
  have lim : Tendsto (line y i.1 i.2) (𝓝 0) (𝓝 y) := by
    simpa only [line_zero] using (line_smooth y i.1 i.2).continuous.tendsto 0
  exact lim.eventually (hs.eventually_mem hy)

private lemma along {f : Sector k → ℝ} (i : Axis k) (t : ℝ)
    (h : Data M (line y i.1 i.2 t) (n+1) f) :
    HasDerivAt (f ∘ line y i.1 i.2) (component i f (line y i.1 i.2 t)) t := by
  have d : HasDerivAt (f ∘ line (line y i.1 i.2 t) i.1 i.2)
      (component i f (line y i.1 i.2 t)) 0 := (h.2.2 i).1.hasDerivAt
  have eq (u : ℝ) : line (line y i.1 i.2 t) i.1 i.2 u = line y i.1 i.2 (t+u) := by
    simp only [line_eq, add_smul, add_assoc]
  simpa only [Function.comp_def, eq, add_sub_cancel, mul_one] using
    d.comp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm

-- Take a limit of measurable difference quotients. Outside the common
-- neighbourhood we may replace each quotient by zero.
lemma Family.meas_component (h : Family μ s M (n+1) F g) (hs : IsOpen s)
    (i : Axis k) (hy : y ∈ s) : Measurable (fun a => component i (F a) y) := by
  let q (t : ℝ) (a : α) := t⁻¹ * (F a (line y i.1 i.2 t) - F a y)
  let Q (t : ℝ) := if line y i.1 i.2 t ∈ s then q t else fun _ => 0
  have meas (t) : Measurable (Q t) := by
    unfold Q
    split
    next ht => exact measurable_const.mul ((h.meas _ ht).sub (h.meas y hy))
    exact measurable_const
  apply measurable_of_tendsto_metrizable' (𝓝[≠] (0:ℝ)) meas
  have eq : q =ᶠ[𝓝[≠] (0:ℝ)] Q :=
    ((near hs hy i).filter_mono nhdsWithin_le_nhds).mono fun _ ht => (ite_eq_left ht).symm
  apply Tendsto.congr' eq
  refine tendsto_pi_nhds.mpr fun a => ?_
  simpa only [Function.comp_apply, zero_add, line_zero, smul_eq_mul] using!
    ((h.data a y hy).2.2 i).1.hasDerivAt.tendsto_slope_zero

variable [IsFiniteMeasure μ]

lemma Family.integrable (h : Family μ s M n F g) (hy : y ∈ s) :
    Integrable (fun a => F a y) μ := by
  refine Integrable.of_bound (h.meas y hy).aestronglyMeasurable M (ae_of_all _ fun a => ?_)
  rw [Real.norm_eq_abs]
  exact value (h.data a y hy)

private lemma Family.cont (h : Family μ s M n F g) (hs : IsOpen s) (hy : y ∈ s) :
    ContinuousAt g y := by
  have lim : ContinuousAt (fun z => ∫ a, F a z ∂μ) y := by
    refine tendsto_integral_filter_of_dominated_convergence (F := fun z a => F a z)
      (f := fun a => F a y) (fun _ => M) ?_ ?_ (integrable_const _)
      (ae_of_all _ fun a => (h.data a y hy).cont.tendsto)
    · exact (hs.eventually_mem hy).mono fun z hz => (h.meas z hz).aestronglyMeasurable
    filter_upwards [hs.mem_nhds hy] with z hz
    exact ae_of_all μ fun a => by rw [Real.norm_eq_abs]; exact value (h.data a z hz)
  exact lim.congr ((hs.eventually_mem hy).mono fun z hz => (h.eq z hz).symm)

lemma Family.deriv (h : Family μ s M (n+1) F g) (hs : IsOpen s)
    (i : Axis k) (hy : y ∈ s) :
    HasDerivAt (g ∘ line y i.1 i.2) (∫ a, component i (F a) y ∂μ) 0 := by
  have mem := near hs hy i
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t a => F a (line y i.1 i.2 t))
    (F' := fun t a => component i (F a) (line y i.1 i.2 t))
    (bound := fun _ => M) (x₀ := 0) mem
    (mem.mono fun _ ht => (h.meas _ ht).aestronglyMeasurable)
    (by rw [line_zero]; exact h.integrable hy)
    (by rw [line_zero]; exact (h.meas_component hs i hy).aestronglyMeasurable)
    (ae_of_all _ fun a t ht => by
      rw [Real.norm_eq_abs]
      exact value ((h.data a _ ht).2.2 i).2)
    (integrable_const _) (ae_of_all _ fun a t ht => along i t (h.data a _ ht))
  rw [line_zero] at key
  exact key.2.congr_of_eventuallyEq (mem.mono fun _ ht => h.eq _ ht)

lemma Family.step (h : Family μ s M (n+1) F g) (hs : IsOpen s) (i : Axis k) :
    Family μ s M n (fun a => component i (F a)) (component i g) :=
  ⟨fun _ hy => h.meas_component hs i hy, fun a _ hy => ((h.data a _ hy).2.2 i).2,
    fun _ hy => (h.deriv hs i hy).deriv⟩

private lemma Family.bound (h : Family μ s M n F g) (hy : y ∈ s) :
    |g y| ≤ M * μ.real univ := by
  rw [h.eq y hy, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (ae_of_all μ fun a => by
    rw [Real.norm_eq_abs]; exact value (h.data a y hy))

theorem Family.integral_data (h : Family μ s M n F g) (hs : IsOpen s) (hy : y ∈ s) :
    Data (M * μ.real univ) y n g := by
  induction n generalizing F g with
  | zero => exact ⟨h.bound hy, h.cont hs hy⟩
  | succ n ih =>
    exact ⟨h.bound hy, h.cont hs hy,
      fun i => ⟨(h.deriv hs i hy).differentiableAt, ih (h.step hs i)⟩⟩

end Orient.Evo.MixedIntegral
