import Order.RateCloud
import Order.ExitDiscs
import Orient.Swap.Local

noncomputable section
open LJ Real MeasureTheory Set
open scoped Classical
namespace Orient.Swap.End
open Concrete

theorem RateCloud.integral {a : Params} {U : Correction} {i : ℕ} {L : ℝ} {z : Plane}
    {X : Cloud} {p : Period} (h : RateCloud L z X p) (v : a.Valid) (c : a.Cold)
    (ts : TestScale a) (hr : 1 ≤ (a.R i:ℝ)) (hl : (run a U).spacing i ∈ Ioc (0:ℝ) (K₀ a))
    (sep : separated none a.η X) (scale : reach a i ≤ L) :
    (run a U).exitRate i p (down p X) =
      (∫ w in Metric.closedBall z (10*L), intensity a U i p (down p X) (p.fold w))/(a.R i:ℝ)^2 := by
  let B := Metric.closedBall z (10*L)
  let D := p.fold '' B
  let f := intensity a U i p (down p X)
  have small : p.SmallWindow B := by
    intro x hx y hy
    rw [← dist_eq_norm]
    have tri := dist_triangle x z y
    rw [dist_comm z y] at tri
    linarith only [tri, Metric.mem_closedBall.mp hx, Metric.mem_closedBall.mp hy, h.large, h.pos]
  have sub : D ⊆ p.domain := by
    rintro _ ⟨u, _, rfl⟩
    exact p.fold_mem u
  have near (x) (hx : x ∈ down p X) : Close p z (9*L) x.1 := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, hk⟩ := (p.wrap_spec y.1).2
    refine ⟨k, ?_⟩
    change ‖p.wrap y.1 + p.shift k - z‖ ≤ 9*L
    rw [← hk]
    exact h.near y hy
  have off (w) (hw : w ∈ p.domain \ D) : f w = 0 := by
    have ag : Agree p w (reach a i) (down p X) ∅ := by
      intro x hx
      simp only [Finset.notMem_empty, iff_false]
      intro m
      obtain ⟨k, hk⟩ := close_triangle (near x m) (close_symm hx)
      refine hw.2 ⟨w + p.shift k, Metric.mem_closedBall.mpr ?_,
        (p.fold_add w k).trans (p.fold_id hw.1)⟩
      rw [dist_eq_norm]
      linarith only [hk, scale]
    have zero := prelim_local ts hr hl ag (h.separation sep) (by simp [separated])
      (down_dom p X) (by simp)
    simp only [f, intensity, zero, no_exit, mul_zero, zero_div]
  change (∫ w in p.domain, f w)/(a.R i:ℝ)^2 = (∫ w in B, f (p.fold w))/(a.R i:ℝ)^2
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero p.measurable_domain sub off]
  congr 1
  have mp := p.preserving measurableSet_closedBall small
  have hf : IntegrableOn f p.domain := intensity_int v c
  have meas := (hf.mono_set sub).aestronglyMeasurable
  unfold D at meas ⊢
  rw [← mp.map_eq] at meas ⊢
  exact integral_map mp.measurable.aemeasurable meas

end Orient.Swap.End
