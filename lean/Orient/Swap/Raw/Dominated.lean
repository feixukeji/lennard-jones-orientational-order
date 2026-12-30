import Orient.Swap.Jet.Germ
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Iteration of differentiation under a finite measure. Only the original
integrand needs a measurability proof. Bounds and existence of derivatives
must hold on a common neighbourhood for all integration variables. -/
noncomputable section
open LJ Set MeasureTheory Filter Topology
open scoped Classical
namespace Orient.Swap.Jet

lemma line_add (u : Map) (o : Dir) (s t : ℝ) :
    line (line u o s) o t = line u o (s+t) := by
  ext1 x
  by_cases h : x = o.1
  · simp [line,h,add_smul,add_assoc]
  simp [line,h]

lemma line_deriv {u : Map} {o : Dir} {t : ℝ} {g : Fun}
    (h : DifferentiableAt ℝ (fun s => g (line (line u o t) o s)) 0) :
    HasDerivAt (fun s => g (line u o s)) (diff o g (line u o t)) t := by
  have e : HasDerivAt (fun s => g (line (line u o t) o s)) (diff o g (line u o t)) 0 :=
    h.hasDerivAt
  simpa only [Function.comp_def,line_add,add_sub_cancel,mul_one] using
    e.comp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm

variable {α : Type} [MeasurableSpace α] {w : α → Fun} {Z : Fun} {o : Dir}
  {μ : Measure α} {X : Cloud} {K : ℝ} {k : ℕ}

def Slices (w : α → Fun) := ∀ᶠ u in 𝓝 (id : Map), Measurable fun x => w x u

def Dom (X : Cloud) (k : ℕ) (w : α → Fun) (K : ℝ) :=
  ∀ ops : Word, ops.length ≤ k → (∀ o ∈ ops, Allowed X o) →
    (∀ᶠ u in 𝓝 (id : Map), ∀ x, |Run.partials ops (w x) u| ≤ K) ∧
    (ops.length < k → ∀ o, Allowed X o → ∀ᶠ u in 𝓝 (id : Map), ∀ x,
      DifferentiableAt ℝ (fun t => Run.partials ops (w x) (line u o t)) 0)

lemma Slices.diff (m : Slices w)
    (d : ∀ᶠ u in 𝓝 (id : Map), ∀ x, DifferentiableAt ℝ (fun t => w x (line u o t)) 0) :
    Slices (fun x => diff o (w x)) := by
  unfold Slices at *
  filter_upwards [m.eventually_nhds,d] with u hu du
  let F := fun (t : ℝ) (x : α) => t⁻¹ * (w x (line u o t) - w x u)
  have meas : ∀ᶠ t in 𝓝[≠] (0:ℝ), Measurable (F t) := by
    filter_upwards [((line_limit u o).eventually hu).filter_mono nhdsWithin_le_nhds] with t ht
    exact measurable_const.mul (ht.sub hu.self_of_nhds)
  let G := fun t => if Measurable (F t) then F t else fun _ => 0
  apply measurable_of_tendsto_metrizable' (f := G) (𝓝[≠] (0:ℝ)) (fun t => by
    unfold G; split
    · assumption
    exact measurable_const)
  have eq : F =ᶠ[𝓝[≠] (0:ℝ)] G := meas.mono fun t ht => (ite_eq_left ht).symm
  apply Tendsto.congr' eq
  refine tendsto_pi_nhds.mpr fun x => ?_
  simpa only [zero_add,at_zero,smul_eq_mul] using! (du x).hasDerivAt.tendsto_slope_zero

variable [IsFiniteMeasure μ]

lemma integral_step (m : Slices w)
    (eq : Z =ᶠ[𝓝 (id : Map)] fun u => ∫ x, w x u ∂μ)
    (b : ∀ᶠ u in 𝓝 (id : Map), ∀ x, |w x u| ≤ K)
    (d : ∀ᶠ u in 𝓝 (id : Map), ∀ x, DifferentiableAt ℝ (fun t => w x (line u o t)) 0)
    (b' : ∀ᶠ u in 𝓝 (id : Map), ∀ x, |diff o (w x) u| ≤ K) :
    ∀ᶠ u in 𝓝 (id : Map), HasDerivAt (fun t => Z (line u o t)) (∫ x, diff o (w x) u ∂μ) 0 := by
  have md := m.diff d
  unfold Slices at m md
  filter_upwards [m.eventually_nhds,md,eq.eventuallyEq_nhds,b,(d.and b').eventually_nhds]
    with u hm hm' he hb hu
  have hh := (line_limit u o).eventually hu
  have h₀ : Integrable (fun x => w x (line u o 0)) μ := by
    rw [at_zero]
    refine Integrable.of_bound hm.self_of_nhds.aestronglyMeasurable K (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact hb x
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t x => w x (line u o t)) (F' := fun t x => diff o (w x) (line u o t))
    (bound := fun _ => K) (x₀ := 0) hh
    (((line_limit u o).eventually hm).mono fun _ h => h.aestronglyMeasurable) h₀
    (by rw [at_zero]; exact hm'.aestronglyMeasurable)
    (ae_of_all _ fun x t ht => by rw [Real.norm_eq_abs]; exact ht.2 x)
    (integrable_const _) (ae_of_all _ fun x t ht => line_deriv (ht.1 x))
  rw [at_zero] at key
  exact key.2.congr_of_eventuallyEq (he.comp_tendsto (line_limit u o))

theorem integral_partials (m : Slices w)
    (eq : Z =ᶠ[𝓝 (id : Map)] fun u => ∫ x, w x u ∂μ)
    (dom : Dom X k w K) (ops : Word) (len : ops.length ≤ k) (mem : ∀ o ∈ ops, Allowed X o) :
    Slices (fun x => Run.partials ops (w x)) ∧
    (Run.partials ops Z =ᶠ[𝓝 (id : Map)] fun u => ∫ x, Run.partials ops (w x) u ∂μ) ∧
    (ops.length < k → SmoothAt X (Run.partials ops Z)) := by
  have step (l : Word) (hl : l.length < k) (al : ∀ i ∈ l, Allowed X i)
      (ml : Slices (fun x => Run.partials l (w x)))
      (el : Run.partials l Z =ᶠ[𝓝 (id : Map)] fun u => ∫ x, Run.partials l (w x) u ∂μ)
      (i) (hi : Allowed X i) :=
    integral_step (o := i) ml el (dom l hl.le al).1 ((dom l hl.le al).2 hl i hi)
      (dom (i::l) hl (List.forall_mem_cons.mpr ⟨hi,al⟩)).1
  suffices h : Slices (fun x => Run.partials ops (w x)) ∧
      (Run.partials ops Z =ᶠ[𝓝 (id : Map)] fun u => ∫ x, Run.partials ops (w x) u ∂μ) from
    ⟨h.1,h.2,fun hl i hi => (step ops hl mem h.1 h.2 i hi).mono fun _ d => d.differentiableAt⟩
  induction ops with
  | nil => exact ⟨m,eq⟩
  | cons i l ih =>
    have hl : l.length < k := len
    obtain ⟨hi,al⟩ := List.forall_mem_cons.mp mem
    obtain ⟨ml,el⟩ := ih hl.le al
    exact ⟨ml.diff ((dom l hl.le al).2 hl i hi),(step l hl al ml el i hi).mono fun _ d => d.deriv⟩

end Orient.Swap.Jet
