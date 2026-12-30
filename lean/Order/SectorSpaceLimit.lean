import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Closedness of the relations between successive derivatives on an open set. -/
noncomputable section
open Set Filter Topology
namespace Orient.Evo.SectorSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} {f : ℕ → E → ℝ} {g : E → ℝ}
  {J : E → FormalMultilinearSeries ℝ E ℝ}

-- Currying the first variable is isometric. Thus the next component
-- converges uniformly in the operator norm used by the derivative theorem.
private lemma limit_step {m : ℕ} (hs : IsOpen s) (hm : m < 7)
    (smooth : ∀ i, ∀ x ∈ s, ContDiffAt ℝ 7 (f i) x)
    (cur : TendstoUniformlyOn (fun i => iteratedFDeriv ℝ m (f i)) (fun x => J x m) atTop s)
    (next : TendstoUniformlyOn (fun i => iteratedFDeriv ℝ (m+1) (f i))
      (fun x => J x (m+1)) atTop s) (x : E) (hx : x ∈ s) :
    HasFDerivAt (fun y => J y m) (J x (m+1)).curryLeft x := by
  let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => E) ℝ
  have derivs : TendstoUniformlyOn (fun i => fderiv ℝ (iteratedFDeriv ℝ m (f i)))
      (fun y => C (J y (m+1))) atTop s := by
    simp only [fderiv_iteratedFDeriv]
    exact C.isometry.uniformContinuous.comp_tendstoUniformlyOn next
  refine hasFDerivAt_of_tendstoUniformlyOn hs derivs ?_ (fun _ h => cur.tendsto_at h) hx
  intro i y hy
  exact ((smooth i y hy).differentiableAt_iteratedFDeriv (m := m)
    (by exact_mod_cast hm)).hasFDerivAt

theorem limit_jets (hs : IsOpen s) (smooth : ∀ i, ∀ x ∈ s, ContDiffAt ℝ 7 (f i) x)
    (point : ∀ x ∈ s, Tendsto (fun i => f i x) atTop (𝓝 (g x)))
    (jets : ∀ m : ℕ, m ≤ 7 →
      TendstoUniformlyOn (fun i => iteratedFDeriv ℝ m (f i)) (fun x => J x m) atTop s) :
    ∀ x ∈ s, ContDiffAt ℝ 7 g x ∧
      ∀ m : ℕ, m ≤ 7 → J x m = iteratedFDeriv ℝ m g x := by
  have series : HasFTaylorSeriesUpToOn 7 g J s := by
    constructor
    · intro x hx
      have h := (jets 0 (by decide)).tendsto_at hx
      have t := (continuousMultilinearCurryFin0 ℝ E ℝ).continuous.continuousAt.tendsto.comp h
      exact tendsto_nhds_unique t (point x hx)
    · intro m hm x hx
      have lt : m < 7 := by exact_mod_cast hm
      exact (limit_step hs lt smooth (jets m lt.le) (jets (m+1) lt) x hx).hasFDerivWithinAt
    intro m hm
    apply (jets m (by exact_mod_cast hm)).continuousOn
    exact (Eventually.of_forall fun i x hx =>
      ((smooth i x hx).continuousAt_iteratedFDeriv hm).continuousWithinAt).frequently
  have on : ContDiffOn ℝ 7 g s := HasFTaylorSeriesUpToOn.contDiffOn (n := 7) series
  intro x hx
  have atx := on.contDiffAt (hs.mem_nhds hx)
  refine ⟨atx, fun m hm => ?_⟩
  have le : (m : WithTop ℕ∞) ≤ 7 := by exact_mod_cast hm
  exact (series.eq_iteratedFDerivWithin_of_uniqueDiffOn le hs.uniqueDiffOn hx).trans
    (iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn (atx.of_le le) hx)

end Orient.Evo.SectorSpace
