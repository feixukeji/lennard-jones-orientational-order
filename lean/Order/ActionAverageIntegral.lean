import Order.ActionAverageDefs
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Signed integration of coordinate derivatives, including continuity at
the highest order. The integration variables share one finite set of sites. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Action.Average
open Swap.Jet

def Reads (S : Finset Plane) (g : Fun) :=
  ∀ u v : Map, (∀ z ∈ S, u z = v z) → g u = g v

variable {S : Finset Plane} {g : Fun}

lemma Reads.partials (h : Reads S g) (l : Swap.Word) : Reads S (Run.partials l g) := by
  induction l with
  | nil => exact h
  | cons o l ih =>
    intro u v e
    have eq : (fun t => Run.partials l g (line u o t)) =
        fun t => Run.partials l g (line v o t) := by
      funext t
      apply ih
      intro z hz
      by_cases he : z = o.1
      · subst z
        simp only [line, Function.update_self, e _ hz]
      simp only [line, Function.update_of_ne he, e _ hz]
    exact congrArg (fun f => deriv f 0) eq

private def project (S : Finset Plane) (u : Map) (z : S) := u z.val
private def extend (S : Finset Plane) (v : S → Plane) (z : Plane) :=
  if h : z ∈ S then v ⟨z,h⟩ else z

private lemma extend_limit (S : Finset Plane) :
    Tendsto (extend S) (𝓝 (project S id)) (𝓝 (id : Map)) := by
  have cont : Continuous (extend S) := by
    refine continuous_pi fun z => ?_
    by_cases hz : z ∈ S
    · simp only [extend, dite_eq_left hz]
      exact continuous_apply _
    simp only [extend, dite_eq_right hz]
    exact continuous_const
  have eq : extend S (project S id) = id := by
    funext z
    simp [extend, project]
  simpa only [eq] using cont.tendsto (project S id)

variable {α : Type} [MeasurableSpace α] {w : α → Fun} {K : ℝ}
  {X : Cloud} {k : ℕ} (μ : Measure α) [IsFiniteMeasure μ]

-- The neighbourhood filter used for dominated convergence is on the finite
-- product. The full function space need not have a countable local basis.
private lemma integral_cont (m : Slices w)
    (b : ∀ᶠ u in 𝓝 (id : Map), ∀ x, |w x u| ≤ K)
    (reads : ∀ x, Reads S (w x)) (c : ∀ x, ContinuousAt (w x) id) :
    ContinuousAt (fun u => ∫ x, w x u ∂μ) id := by
  have lim := extend_limit S
  have dc : Tendsto (fun v => ∫ x, w x (extend S v) ∂μ) (𝓝 (project S id))
      (𝓝 (∫ x, w x id ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun v x => w x (extend S v)) (f := fun x => w x id) (fun _ => K)
      ?_ ?_ (integrable_const _) (ae_of_all μ fun x => (c x).tendsto.comp lim)
    · exact (lim.eventually m).mono fun _ h => h.aestronglyMeasurable
    filter_upwards [lim.eventually b] with v hv
    exact ae_of_all μ fun x => by rw [Real.norm_eq_abs]; exact hv x
  have proj : Continuous (project S) := continuous_pi fun z => continuous_apply z.val
  apply (dc.comp (proj.tendsto id)).congr
  intro u
  exact integral_congr_ae (ae_of_all μ fun x =>
    reads x _ _ fun z hz => by simp only [extend, dite_eq_left hz, project])

theorem integral_regular (m : Slices w) (dom : Dom X k w K)
    (reads : ∀ x, Reads S (w x)) (c : ∀ x, ContWords X k (w x)) :
    RegularAt X k (fun u => ∫ x, w x u ∂μ) (K * μ.real univ) := by
  have steps := integral_partials (μ := μ) (Z := fun u => ∫ x, w x u ∂μ)
    m (EventuallyEq.refl _ _) dom
  constructor
  · apply Words.bound
    intro ops len mem
    obtain ⟨_, eq, smooth⟩ := steps ops len mem
    refine ⟨?_, smooth⟩
    rw [eq.eq_of_nhds, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (ae_of_all μ fun x => by
      rw [Real.norm_eq_abs]
      exact (dom ops len mem).1.self_of_nhds x)
  intro ops len mem
  obtain ⟨meas, eq, _⟩ := steps ops len mem
  exact (integral_cont μ meas (dom ops len mem).1 (fun x => (reads x).partials ops)
    (fun x => c x ops len mem)).congr eq.symm

end Orient.Evo.Action.Average
