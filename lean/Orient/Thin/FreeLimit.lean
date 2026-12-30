import Orient.Thin.Window

/-! The ordinary-space partition function is the pointwise limit of
the periodic partition functions. The same limit is obtained after any
Euclidean change of coordinates on a fixed observation window. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin

def Inside (X : Sites) (z : Plane) (R : ℝ) := ∀ x ∈ X, dist x z < R - 2
def Apart (η : ℝ) (X : Sites) := ∀ x ∈ X, ∀ y ∈ X, x ≠ y → η < ‖x-y‖

variable {p : Period} {η β μ M R : ℝ} {w : Window} {z : Plane} {X Y : Sites}

lemma ball_fit (z : Plane) (hp : 4*R < p.L) : p.SmallWindow (Metric.ball z R) := by
  intro x hx y hy
  rw [← dist_eq_norm]
  have h := dist_triangle x z y
  rw [dist_comm z y] at h
  linarith [Metric.mem_ball.mp hx,Metric.mem_ball.mp hy,dist_nonneg (x := x) (y := z)]

lemma flat_ball (hp : 4*R < p.L) {x y : Plane} (hx : x ∈ Metric.ball z R)
    (hy : y ∈ Metric.ball z R) : d p x y = ‖x-y‖ := by
  have h := dist_triangle x z y
  rw [dist_comm z y,dist_eq_norm x y] at h
  simpa only [Period.shift_zero,add_zero] using (d_short (x := x) (y := y) (p := p) (v := 0)
    (by rw [p.shift_zero,add_zero]; linarith [Metric.mem_ball.mp hx,Metric.mem_ball.mp hy]))

lemma Inside.mem (h : Inside X z R) : (X : Set Plane) ⊆ Metric.ball z R :=
  fun x hx => Metric.mem_ball.mpr (by linarith [h x hx])

lemma Inside.iso (h : Inside X z R) (f : Plane ≃ᵢ Plane) : Inside (X.image f) (f z) R := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  rw [f.dist_eq]; exact h x hx

lemma Apart.iso (h : Apart η X) (f : Plane ≃ᵢ Plane) : Apart η (X.image f) := by
  intro a ha b hb he
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  rw [← dist_eq_norm,f.dist_eq,dist_eq_norm]
  exact h x hx y hy fun e => he (congrArg f e)

lemma hard_wrap (hη : 0 < η) (hx : Apart η X) (hi : Inside X z R) (hp : 4*R < p.L) :
    hard η p (wrapSet p X) ≠ 0 := by
  apply ne_of_gt
  apply hard_pos hη
  intro a ha b hb he
  obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy',rfl⟩ := Finset.mem_image.mp hb
  rw [d_fold_both,flat_ball hp (hi.mem hx') (hi.mem hy')]
  exact hx x hx' y hy' fun e => he (congrArg _ e)

lemma accessible_ball (hη : η ≤ 1) (hi : Inside X z R) (p : Period) :
    accessible p η (wrapSet p X) ⊆ p.fold '' Metric.ball z R := by
  intro y hy
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_iUnion₂.mp hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  refine ⟨b+p.shift (p.index x),Metric.mem_ball.mpr ?_,p.fold_add _ _⟩
  have h : dist (b+p.shift (p.index x)) x = dist b (p.fold x) := by
    rw [dist_eq_norm,dist_eq_norm,Period.fold]; congr 1; abel
  linarith [dist_triangle (b+p.shift (p.index x)) x z,hi x hx,Metric.mem_ball.mp hb]

lemma part_window (w : Window) (β μ : ℝ) (hη : 0 < η) (hη' : η ≤ 1)
    (hi : Inside X z R) (p : Period) :
    part w β μ η p (conf (wrapSet p X)) =
      ∫⁻ T, integrand w β μ η p (conf (wrapSet p X)) T ∂mQ (p.fold '' Metric.ball z R) := by
  refine restrict_mQ (p.measurable_image measurableSet_ball) p.measurable_domain
    (by rintro _ ⟨x,_,rfl⟩; exact p.fold_mem _) (integrand_meas _ _ _ _ _ _) ?_
  intro T ht hne
  have hq : score η p (conf (wrapSet p X)) T ≠ 0 := by
    intro e
    exact hne (by rw [integrand,e,mul_zero,ENNReal.ofReal_zero])
  have ha := reject_anchor hη _ rfl hq
  rw [sites_conf (wrap_dom _ _)] at ha
  intro y hy
  exact accessible_ball hη' hi p (anchored_mem ha (mem_sites.mpr ⟨hy,ht hy⟩) (ht hy))

def ballSites (z : Plane) (R : ℝ) := clip (Λ := Metric.ball z R) Metric.isBounded_ball
def ballPart (w : Window) (β μ η : ℝ) (X : Sites) (z : Plane) (R : ℝ) :=
  ∫⁻ T, freeMass w β μ η X (ballSites z R T) ∂mQ (Metric.ball z R)

lemma ball_part_limit (hη : 0 < η) (hβ : 1 ≤ β)
    (hreg : ∀ {p : Period}, 4 < p.L → Regime w p β μ η M)
    (hi : Inside X z R) (hx : Apart η X) (f : Plane ≃ᵢ Plane) :
    Tendsto (fun j => part w β μ η (growing j) (conf (wrapSet (growing j) (X.image f))))
      atTop (𝓝 (ballPart w β μ η X z R)) := by
  let Λ := Metric.ball z R
  let Δ := Metric.ball (f z) R
  have hb : Bornology.IsBounded Λ := Metric.isBounded_ball
  have hf : MeasurePreserving f (volume.restrict Λ) (volume.restrict Δ) := by
    have h := (iso_volume f).restrict_preimage (measurableSet_ball (x := f z) (ε := R))
    rwa [f.preimage_ball,f.symm_apply_apply] at h
  let F := fun (p : Period) (T : Config) => integrand w β μ η p (conf (wrapSet p (X.image f)))
    (carry hb (p.fold ∘ f) T)
  have hp (p : Period) (h : 4*R < p.L) :
      MeasurePreserving (p.fold ∘ f) (volume.restrict Λ) (volume.restrict (p.fold '' Δ)) ∧
      InjOn (p.fold ∘ f) Λ := by
    have hm : MapsTo f Λ Δ := fun x h => by
      rw [show Δ = _ from (f.image_ball z R).symm]; exact mem_image_of_mem f h
    exact ⟨(p.preserving measurableSet_ball (ball_fit _ h)).comp hf,
      (p.small_inj (ball_fit _ h)).comp f.injective.injOn hm⟩
  have hL := grows.eventually (eventually_gt_atTop (4*R))
  have h4 := grows.eventually (eventually_gt_atTop 4)
  have he : ∀ᶠ j in atTop, (∫⁻ T, F (growing j) T ∂mQ Λ) =
      part w β μ η (growing j) (conf (wrapSet (growing j) (X.image f))) := by
    filter_upwards [hL,h4] with j hj hj'
    rw [part_window w β μ hη (by linarith [(hreg hj').hs]) (hi.iso f)]
    exact carry_integral hb measurableSet_ball (hp _ hj).1 (hp _ hj).2 (integrand_meas _ _ _ _ _ _)
  have eq (p : Period) (T : Config) :
      F p T = siteMass w p β μ η (wrapSet p (X.image f)) (wrapSet p ((clip hb T).image f)) := by
    unfold F carry
    rw [show (clip hb T).image (p.fold ∘ f) = wrapSet p ((clip hb T).image f) by
      rw [wrapSet,Finset.image_image]]
    exact integrand_conf _ _ _ _ (wrap_dom _ _) (wrap_dom _ _)
  refine Tendsto.congr' he (tendsto_lintegral_filter_of_dominated_convergence
    (F := fun j => F (growing j)) (fun _ => 1) ?_ ?_ ?_ ?_)
  · filter_upwards [hL] with j hj
    exact (integrand_meas _ _ _ _ _ _).comp
      (carry_meas hb measurableSet_ball (hp _ hj).1.measurable (hp _ hj).2)
  · filter_upwards [hL,h4] with j hj hj'
    filter_upwards [ae_window hb measurableSet_ball X] with T ht
    have hd : Disjoint (wrapSet (growing j) (X.image f))
        (wrapSet (growing j) ((clip hb T).image f)) := by
      rw [wrapSet,wrapSet,Finset.image_image,Finset.image_image,Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨u,hu,e⟩ := Finset.mem_image.mp hy'
      have he := (hp _ hj).2 (mem_clip.mp hu).2 (hi.mem hx') e
      exact Finset.disjoint_left.mp ht.2 hx' (he ▸ hu)
    rw [eq]
    refine ((hreg hj').initial (wrap_dom _ _) (hard_wrap hη (hx.iso f) (hi.iso f) hj)
      ⟨wrap_dom _ _,hd⟩).trans ?_
    have hM := (hreg hj').hM
    rw [← ex_zero]
    exact ex_mono (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
  · rw [lintegral_const,one_mul,mQ_univ hb.measure_lt_top.ne]
    exact ENNReal.ofReal_ne_top
  · refine Eventually.of_forall fun T => ?_
    simp only [eq]
    have h := siteMass_limit w β μ η (X.image f) ((clip hb T).image f)
    rw [freeMass_iso] at h
    exact h

end Orient.Thin
