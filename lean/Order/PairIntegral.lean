import Order.PairTotal

noncomputable section
open LJ Real Finset MeasureTheory Filter
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

theorem pair_drift_integrable (w : Window) :
    ∀ᶠ a in table w, ∀ l ∈ interval a.w, ∀ {b : Record} {p : Period} {y : b.Space}
      (G : Net b p y l a.analytic) (θ : G.Angles) (R : ℝ) (V : Finset Lattice), 0 ∉ V →
      ∀ μ : Measure (InputVec b), MemLp id 2 μ → Integrable (G.routedDrift a θ R V) μ := by
  obtain ⟨A,_,jet⟩ := Mod.pair_jet w (base_pos w)
  filter_upwards [jet,half_margin w] with a bound mar
  intro l mem b p y G θ R V nz μ hm
  rw [mar.1] at mem
  have low : baseLength w ≤ l := by linarith only [base_le mem,base_pos w]
  have image (L : InputVec b →L[ℝ] Plane) : MemLp (fun x => ‖L x‖) 2 μ :=
    (L.lipschitzWith.comp_memLp (map_zero L) hm).norm
  unfold routedDrift
  refine integrable_finsetSum _ fun v hv => integrable_finsetSum _ fun s _ => ?_
  unfold pairDrift
  by_cases deep : G.pairDeep s v
  swap
  · simp [deep]
  let z := triPoint l v
  let u := G.chartError θ s v
  let L := G.sampleMap false s v
  let H := G.tiltMap θ s v
  have len : baseLength w ≤ ‖z‖ := low.trans (Mod.tri_le (ne_of_mem_of_not_mem hv nz) l)
  have cont : Continuous (fun x => fderiv ℝ (Mod.pairJoint a) (z,L x) (u,H x)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have df := ((bound z len (L x)).1.fderiv_right (m := 1) (by norm_num)).continuousAt
    have along := df.comp (f := fun y => (z,L y))
      (continuousAt_const.prodMk L.continuous.continuousAt)
    exact along.clm_apply (continuousAt_const.prodMk H.continuous.continuousAt)
  have major := ((image L).const_mul (A/‖z‖^8)).integrable_mul
    ((image H).add ((image L).const_mul (‖u‖/‖z‖)))
  simp only [ite_eq_left deep,naturalRead,shiftRead,← G.tiltMap_apply]
  refine major.mono' cont.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact ((bound z len (L x)).2.2 u (H x)).1

end Orient.Vib.Pinned.Net
