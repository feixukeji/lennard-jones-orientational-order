import Order.VolumeKernel
import Order.RootWindow

noncomputable section
open LJ LJ.Exp Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Thin.Cluster

theorem restricted_kernel {n k : ℕ} {p : Period} {R : ℝ} {z : Plane}
    (hr : 4*R < p.L) (x : Plane) {C : ℝ}
    (hm : Measurable (volumeKernel p k (0 : Fin (n+1)) x))
    (h : (∫⁻ y, ENNReal.ofReal (volumeKernel p k (0 : Fin (n+1)) x y)
      ∂productLaw p (Fin (n+1))) ≤ ENNReal.ofReal C) :
    (∫⁻ y, ENNReal.ofReal (volumeKernel p k (0 : Fin (n+1)) x (p.fold ∘ y))
      ∂Measure.pi (fun _ : Fin (n+1) => volume.restrict (Metric.ball z R))) ≤ ENNReal.ofReal C := by
  let D := lb (Fin (n+1)) (p.fold '' Metric.ball z R)
  have hD : MeasurableSet D := measurableSet_lb _ (p.measurable_image measurableSet_ball)
  have hsub : D ⊆ lb (Fin (n+1)) p.domain := by
    intro y hy
    refine mem_lb.mpr fun i => ?_
    obtain ⟨v,_,hv⟩ := mem_lb.mp hy i
    rw [← hv]
    exact p.fold_mem _
  have mp : MeasurePreserving (fun y : Args (n+1) => p.fold ∘ y)
      (Measure.pi (fun _ : Fin (n+1) => volume.restrict (Metric.ball z R)))
      ((productLaw p (Fin (n+1))).restrict D) := by
    rw [product_eq,Measure.restrict_restrict hD,Set.inter_eq_left.mpr hsub]
    unfold D lb
    rw [volume_pi,Measure.restrict_pi_pi]
    exact measurePreserving_pi _ _ fun _ => p.preserving measurableSet_ball (ball_fit z hr)
  exact (mp.lintegral_comp hm.ennreal_ofReal).le.trans ((setLIntegral_le_lintegral D _).trans h)

theorem step_integral {w : Window} {η β μ R : ℝ} {p : Period} {z : Plane}
    {k : ℕ} {x : Args k} {u : Step k} (hs : Suitable w η) (hp : 4 < p.L)
    (hb : 1 ≤ β) (hm : μ ≤ w.hi) (hx : Room η p x [u]) (hi : ∀ i, dist (x i) z < R-3)
    (hr : 4*R < p.L) (A : Finset (Fin k)) (n : ℕ) :
    let ν := Measure.pi (fun _ : Fin (n+1) => volume.restrict (Metric.ball z R))
    let F := fun y => endpoints u (rootedFn w β μ η p (p.fold ∘ y) (n := n)) x A
    (∀ᵐ y ∂ν, Function.Injective y ∧ ∀ i, y i ∈ Metric.ball z R) ∧
    Integrable F ν ∧ endpoints u (contribution w β μ η p n) x A =
        (∫ y, F y ∂ν) / (n+1).factorial := by
  intro ν F
  constructor
  · have hν : ν = volume.restrict (lb (Fin (n+1)) (Metric.ball z R)) := by
      rw [lb,volume_pi,Measure.restrict_pi_pi]
    rw [hν]
    filter_upwards [ae_restrict_of_ae (Local.ae_injective (n+1)),
      ae_restrict_mem (measurableSet_lb (Fin (n+1)) measurableSet_ball)] with y hinj hy
    exact ⟨hinj,mem_lb.mp hy⟩
  have near (v : Args k) (hv : ‖v-x‖ ≤ radius [u]) (i : Fin k) : dist (v i) z < R-2 := by
    have d : dist (v i) (x i) ≤ radius [u] := by
      rw [dist_eq_norm]
      exact (norm_le_pi_norm (v-x) i).trans hv
    linarith [dist_triangle (v i) (x i) z,hi i,hx.1]
  have h₁ : ‖x+shift u-x‖ ≤ radius [u] := by simp [radius]
  have h₀ : ‖x-x‖ ≤ radius [u] := by simpa using radius_nonneg [u]
  obtain ⟨i₁,e₁⟩ := root_window hs hp hb hm (hx.2 _ h₁) (near _ h₁) hr A n
  obtain ⟨i₀,e₀⟩ := root_window hs hp hb hm (hx.2 _ h₀) (near _ h₀) hr (omitAt u A) n
  refine ⟨(i₁.sub i₀).div_const (divisor u),?_⟩
  simp only [F,endpoints,contribution,e₁,e₀,integral_div]
  rw [integral_sub i₁ i₀,← sub_div,div_right_comm]

end Orient.Thin.Cluster
