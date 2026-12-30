import Orient.Thin.Tensor

noncomputable section
open LJ LJ.Exp MeasureTheory
open scoped Classical
namespace Orient.Thin.Cluster

private lemma rootedFn_outside {w : Window} {η β μ R : ℝ} {p : Period} {z : Plane}
    {k n : ℕ} {x : Args k} {y : Args (n+1)} {i : Fin (n+1)}
    (hs : Suitable w η) (hi : ∀ j, dist (x j) z < R-2) (A : Finset (Fin k))
    (hy : y i ∈ p.domain) (hout : y i ∉ p.fold '' Metric.ball z R) :
    rootedFn w β μ η p y x A = 0 := by
  have hx : Inside (A.image x) z R := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    exact hi j
  have hball := accessible_ball (η := η) (by linarith [hs.2.1]) hx p
  rw [wrapSet,Finset.image_image] at hball
  let f := evalSet (density w β μ η p x A) y
  have hz (T : Finset (Fin (n+1))) (ht : i ∈ T) : f T = 0 := by
    have hscore : score η p (labelled p x A) (conf (T.image y)) = 0 := by
      by_contra h
      have ha := reject_anchor hs.1 _ rfl h
      rw [labelled_sites] at ha
      exact hout (hball (anchored_mem ha (mem_sites.mpr ⟨Finset.mem_image_of_mem y ht,hy⟩) hy))
    unfold f
    rw [evalSet,density,kernel,hscore,mul_zero,mul_zero]
  -- At label i the weights equal their own zero difference. Change.root
  -- propagates this through the inverse sequence and the rooted convolution.
  have hc : Change i 1 f f f := by
    intro T
    by_cases ht : i ∈ T
    · simp [ChangeAt,ht,hz T ht]
    · simp [ChangeAt,ht]
  change rooted f 0 (Finset.univ.erase 0) = 0
  simpa only [sub_self,zero_div] using hc.root (Finset.mem_univ i) (Finset.mem_univ 0)

theorem root_window {w : Window} {η β μ R : ℝ} {p : Period} {z : Plane}
    {k : ℕ} {x : Args k} (hs : Suitable w η) (hp : 4 < p.L) (hb : 1 ≤ β) (hm : μ ≤ w.hi)
    (hx : x ∈ sectorSet η p k) (hi : ∀ i, dist (x i) z < R-2) (hr : 4*R < p.L)
    (A : Finset (Fin k)) (n : ℕ) :
    let ν := Measure.pi (fun _ : Fin (n+1) => volume.restrict (Metric.ball z R))
    let F := fun y => rootedFn w β μ η p (p.fold ∘ y) x A
    Integrable F ν ∧ rootInt p (density w β μ η p x A) n = ∫ y, F y ∂ν := by
  intro ν F
  let D := lb (Fin (n+1)) (p.fold '' Metric.ball z R)
  have hD : MeasurableSet D := measurableSet_lb _ (p.measurable_image measurableSet_ball)
  have hsub : D ⊆ lb (Fin (n+1)) p.domain := by
    intro y hy
    refine mem_lb.mpr fun i => ?_
    obtain ⟨u,_,hu⟩ := mem_lb.mp hy i
    rw [← hu]
    exact p.fold_mem _
  have mp : MeasurePreserving (fun y : Args (n+1) => p.fold ∘ y) ν
      ((productLaw p (Fin (n+1))).restrict D) := by
    rw [product_eq,Measure.restrict_restrict hD,Set.inter_eq_left.mpr hsub]
    unfold D lb
    rw [volume_pi,Measure.restrict_pi_pi]
    exact measurePreserving_pi _ _ fun _ => p.preserving measurableSet_ball (ball_fit z hr)
  let G := fun y : Args (n+1) => rootedFn w β μ η p y x A
  have hg : Nice (productLaw p (Fin (n+1))) G := (profile hs hp hb hm hx A).root_nice 0
  have hz : ∀ᵐ y ∂productLaw p (Fin (n+1)), y ∉ D → G y = 0 := by
    filter_upwards [product_ae p (n+1)] with y hy hout
    obtain ⟨i,hi'⟩ := not_forall.mp (mt mem_lb.mpr hout)
    exact rootedFn_outside hs hi A (hy.2 i) hi'
  refine ⟨mp.integrable_comp_of_integrable hg.integrable.restrict,
    (setIntegral_eq_integral_of_ae_compl_eq_zero hz).symm.trans ?_⟩
  rw [← mp.map_eq]
  exact integral_map mp.measurable.aemeasurable hg.meas.aestronglyMeasurable

end Orient.Thin.Cluster
