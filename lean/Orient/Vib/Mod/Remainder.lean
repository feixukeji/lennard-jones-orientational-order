import Orient.Vib.Mod.Line

/-! Uniform second order Taylor error on a compact family of germs.
Only continuity of the Hessian is needed to choose a common relative radius. -/
noncomputable section
open Filter Topology Set Metric
namespace Orient.Vib.Mod

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {x : E} {r δ : ℝ}

def residual (f : E → ℝ) (x : E) :=
  f x - f 0 - fderiv ℝ f 0 x - quad (D₂ f 0) x

lemma residual_smooth (p : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 2 (residual f) x := by
  unfold residual quad
  exact ((p.sub contDiffAt_const).sub (fderiv ℝ f 0).contDiff.contDiffAt).sub
    (((D₂ f 0).contDiff.contDiffAt.clm_apply contDiffAt_id).div_const _)

lemma residual_deriv (p : ContDiffAt ℝ 2 f 0) (q : ContDiffAt ℝ 2 f x) :
    fderiv ℝ (residual f) x = fderiv ℝ f x - fderiv ℝ f 0 - D₂ f 0 x := by
  have d := (q.differentiableAt (by norm_num)).hasFDerivAt
  have s : ∀ u v, D₂ f 0 u v = D₂ f 0 v u := p.isSymmSndFDerivAt (by simp)
  exact (((d.sub_const (f 0)).sub (fderiv ℝ f 0).hasFDerivAt).sub (quad_deriv s x)).fderiv

lemma residual_hess (p : ContDiffAt ℝ 2 f 0) (q : ContDiffAt ℝ 2 f x) :
    D₂ (residual f) x = D₂ f x - D₂ f 0 := by
  have e : fderiv ℝ (residual f) =ᶠ[𝓝 x] fun y =>
      fderiv ℝ f y - fderiv ℝ f 0 - D₂ f 0 y :=
    (q.eventually (by simp)).mono fun _ h => residual_deriv p h
  have d := ((q.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  exact (((d.sub_const (fderiv ℝ f 0)).sub (D₂ f 0).hasFDerivAt).congr_of_eventuallyEq e).fderiv

lemma origin_bounds (hr : 0 ≤ r) (hd : 0 ≤ δ) (z : f 0 = 0) (d : fderiv ℝ f 0 = 0)
    (s : ∀ y, ‖y‖ ≤ r → ContDiffAt ℝ 2 f y ∧ ‖D₂ f y‖ ≤ δ) (hx : ‖x‖ ≤ r) :
    ‖fderiv ℝ f x‖ ≤ δ*‖x‖ ∧ |f x| ≤ δ*r*‖x‖ := by
  let B := closedBall (0:E) r
  have b : (0:E) ∈ B := mem_closedBall_self hr
  have cv := convex_closedBall (0:E) r
  have p (y) (hy : y ∈ B) := s y (mem_closedBall_zero_iff.mp hy)
  have g (y) (hy : y ∈ B) : ‖fderiv ℝ f y‖ ≤ δ*‖y‖ := by
    simpa only [d,sub_zero] using cv.norm_image_sub_le_of_norm_fderiv_le
      (fun u hu => ((p u hu).1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      (fun u hu => (p u hu).2) b hy
  have m : x ∈ B := mem_closedBall_zero_iff.mpr hx
  refine ⟨g x m,?_⟩
  simpa only [z,sub_zero,Real.norm_eq_abs] using cv.norm_image_sub_le_of_norm_fderiv_le
    (fun u hu => (p u hu).1.differentiableAt (by norm_num))
    (fun u hu => (g u hu).trans (mul_le_mul_of_nonneg_left
      (mem_closedBall_zero_iff.mp hu) hd)) b m

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {S : Set P} {F : P → E → ℝ}

lemma partial_smooth {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : P → E → G} {w : P × E} {n : ℕ}
    (h : ContDiffAt ℝ (n+1) (Function.uncurry f) w) :
    ContDiffAt ℝ n (Function.uncurry fun p => fderiv ℝ (f p)) w := by
  have a : ContDiffAt ℝ (n+1)
      (Function.uncurry fun y : P × E => f y.1) (w,w.2) :=
    h.comp (w,w.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact a.fderiv contDiffAt_snd le_rfl

lemma uniform_residual (c : IsCompact S) (h : ∀ p ∈ S,
    ContDiffAt ℝ 2 (Function.uncurry F) (p,0)) (hd : 0 < δ) :
    ∃ r > 0, ∀ p ∈ S, ∀ x, ‖x‖ ≤ r →
      ContDiffAt ℝ 2 (residual (F p)) x ∧ ‖D₂ (residual (F p)) x‖ ≤ δ := by
  let T : Set (P × E) := {w | ContDiffAt ℝ 2 (Function.uncurry F) w ∧
    ‖D₂ (F w.1) w.2 - D₂ (F w.1) 0‖ < δ}
  have s : S ×ˢ {(0:E)} ⊆ interior T := by
    rintro ⟨p,y⟩ ⟨hp,hy⟩
    change y = 0 at hy
    subst y
    have a := h p hp
    have b : ContinuousAt (Function.uncurry fun p => D₂ (F p)) (p,0) :=
      (partial_smooth (n := 0) (partial_smooth (n := 1) a)).continuousAt
    have g : ContinuousAt (fun w : P × E => D₂ (F w.1) 0) (p,0) :=
      b.comp (x := (p,0)) (f := fun w : P × E => (w.1,0)) (continuousAt_fst.prodMk continuousAt_const)
    apply mem_interior_iff_mem_nhds.mpr
    change ContinuousAt (fun w : P × E => D₂ (F w.1) w.2) (p,0) at b
    have d : ContinuousAt (fun w : P × E => D₂ (F w.1) w.2 - D₂ (F w.1) 0) (p,0) :=
      ContinuousAt.sub b g
    have m : Continuous (fun T : E →L[ℝ] E →L[ℝ] ℝ => ‖T‖) :=
      continuous_norm (E := E →L[ℝ] E →L[ℝ] ℝ)
    have k := m.continuousAt.comp d
    exact (a.eventually (by simp)).and (k.eventually
      (gt_mem_nhds (show ‖D₂ (F p) 0 - D₂ (F p) 0‖ < δ by
        rw [sub_self,ContinuousLinearMap.opNorm_zero]; exact hd)))
  obtain ⟨_,v,_,hv,hs,hz,hv'⟩ := generalized_tube_lemma c isCompact_singleton isOpen_interior s
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds (hz rfl))
  refine ⟨r,hr,fun p hp x hx => ?_⟩
  have a : (p,x) ∈ T := interior_subset (hv' ⟨hs hp,hr' (mem_closedBall_zero_iff.mpr hx)⟩)
  have u : ContDiffAt ℝ 2 (F p) 0 := (h p hp).comp (0:E)
    (f := fun y => (p,y)) (contDiffAt_const.prodMk contDiffAt_id)
  have w : ContDiffAt ℝ 2 (F p) x := a.1.comp x
    (f := fun y => (p,y)) (contDiffAt_const.prodMk contDiffAt_id)
  exact ⟨residual_smooth w,by rw [residual_hess u w]; exact a.2.le⟩

end Orient.Vib.Mod
