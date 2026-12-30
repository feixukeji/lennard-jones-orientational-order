import Order.SectorSpaceGraph
import Order.SectorSpaceLimit

noncomputable section
open LJ Set Filter Topology
open scoped Classical ENNReal
namespace Orient.Evo
open Concrete

namespace SectorSpace
variable {r : Run} {j : ℕ} {p : Period} {k : ℕ} {σ : Fin k → Bits}
  {u : ℕ → Ambient r j p} {v : Ambient r j p}

-- The Taylor-series interface uses all orders and all points. Entries
-- outside the open sector or above order seven play no role in the graph.
private def series (v : Ambient r j p) (σ : Fin k → Bits) (hσ : coloured r j σ)
    (x : Fin k → Plane) : FormalMultilinearSeries ℝ (Fin k → Plane) ℝ :=
  fun n => if hx : x ∈ domain r p k then
    if hn : n ≤ 7 then v.2 ⟨k,σ,hσ,x,hx,n,hn⟩ else 0
  else 0

private lemma series_read (v : Ambient r j p) (hσ : coloured r j σ)
    {x : Fin k → Plane} (hx : x ∈ domain r p k) {n : ℕ} (hn : n ≤ 7) :
    series v σ hσ x n = v.2 ⟨k,σ,hσ,x,hx,n,hn⟩ := by
  simp only [series, dite_eq_left hx, dite_eq_left hn]

private lemma uniform_jets (hu : ∀ i, Good (u i)) (lim : Tendsto u atTop (𝓝 v))
    (hσ : coloured r j σ) (n : ℕ) (hn : n ≤ 7) :
    TendstoUniformlyOn (fun i => iteratedFDeriv ℝ n (readSector p σ (u i).1))
      (fun x => series v σ hσ x n) atTop (domain r p k) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp lim ε hε] with i hi x hx
  rw [series_read v hσ hx hn, ← (hu i k σ hσ x hx).2 n hn, dist_comm, dist_eq_norm]
  rw [dist_eq_norm] at hi
  exact ((lp.norm_apply_le_norm ENNReal.top_ne_zero (u i-v).2 ⟨k,σ,hσ,x,hx,n,hn⟩).trans
    (norm_snd_le (u i-v))).trans_lt hi

lemma graph_closed (r : Run) (j : ℕ) (p : Period) :
    IsClosed (graph r j p : Set (Ambient r j p)) := by
  apply IsSeqClosed.isClosed
  intro u v hu lim
  change ∀ i, Good (u i) at hu
  change Good v
  intro k σ hσ x hx
  have point (y : Fin k → Plane) (_ : y ∈ domain r p k) :
      Tendsto (fun i => readSector p σ (u i).1 y) atTop (𝓝 (readSector p σ v.1 y)) := by
    let X := Finset.univ.image fun i => (p.wrap (y i),σ i)
    have ev := (lp.lipschitzWith_one_eval (E := fun _ : Cloud => ℝ) ∞ X).continuous
    exact (ev.tendsto v.1).comp ((continuous_fst.tendsto v).comp lim)
  obtain ⟨smooth, eq⟩ := limit_jets (domain_open r p k)
    (fun i y hy => (hu i k σ hσ y hy).1) point (uniform_jets hu lim hσ) x hx
  exact ⟨smooth, fun n hn => (series_read v hσ hx hn).symm.trans (eq n hn)⟩

end SectorSpace

open SectorSpace in
theorem sector_space (r : Run) (j : ℕ) (p : Period) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (e : E →ₗ[ℝ] (Cloud → ℝ)), Function.Injective e ∧
      (∀ u, sectorBound r j p (e u) ‖u‖) ∧
      (∀ w M, sectorBound r j p w M → ∃ u, e u = w ∧ ‖u‖ ≤ M) := by
  have complete : CompleteSpace (graph r j p) := (graph_closed r j p).isComplete.completeSpace_coe
  exact ⟨graph r j p, inferInstance, inferInstance, complete, SectorSpace.eval r j p,
    eval_injective r j p, eval_bound, realize⟩

end Orient.Evo
