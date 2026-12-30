import Orient.Thin.FreeJets

/-! Smoothness of the integral in a fixed ball, locally in the retained
labels. The ball is kept fixed when differentiating. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ENNReal ContDiff
namespace Orient.Thin
variable {p : Period} {β η R : ℝ} {k : ℕ} {x : Args k} {z : Plane}

lemma freeKernel_local (w : Window) (β b : ℝ) (hη : 0 < η) (hp : 4*R < p.L)
    (hx : x ∈ localSet η z R k) (T : Config) :
    (fun y => freeKernel w β η p z R y T) =ᶠ[𝓝 x]
      Real.exp ((k : ℝ)*((ballSites z R T).card*b)) • freeNormal w β η b p (ballSites z R T) := by
  filter_upwards [(local_open η z R k).eventually_mem hx] with y hy
  exact freeKernel_eq w β b hη hp hy T

lemma freeKernel_smooth (w : Window) (hb : 0 < β) (hη : 0 < η) (hp : 4*R < p.L)
    (hη' : 4*η < p.L) (z : Plane) (T : Config) :
    ContDiffOn ℝ ∞ (fun y : Args k => freeKernel w β η p z R y T) (localSet η z R k) := by
  obtain ⟨b,C,_,_,h⟩ := freeNormal_jet (z := z) w hb hη hp hη' 0
  refine (local_open _ _ _ _).contDiffOn_iff.mpr fun x hx => ?_
  exact (contDiff_const.smul (h hx T).smooth).contDiffAt.congr_of_eventuallyEq
    (freeKernel_local w β b hη hp hx T)

lemma freeKernel_bound (w : Window) (hb : 0 < β) (hη : 0 < η) (hp : 4*R < p.L)
    (hη' : 4*η < p.L) (z : Plane) (k r : ℕ) :
    ∃ a : ℝ, ∀ T x, x ∈ localSet η z R k →
      ‖iteratedFDeriv ℝ r (fun y => freeKernel w β η p z R y T) x‖ ≤
        Real.exp (a*(ballSites z R T).card) := by
  obtain ⟨b,C,_,hC,h⟩ := freeNormal_jet (z := z) w hb hη hp hη' r
  refine ⟨k*b+r*(k+C),fun T x hx => ?_⟩
  have h1 := h hx T
  rw [((freeKernel_local w β b hη hp hx T).iteratedFDeriv ℝ r).eq_of_nhds,
    iteratedFDeriv_const_smul_apply (h1.smooth.contDiffAt.of_le (by simp)),norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have h2 : ((k : ℝ)+C) * (ballSites z R T).card ≤ Real.exp ((k+C)*(ballSites z R T).card) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_left ((h1.bound r le_rfl).trans
    (pow_le_pow_left₀ (by positivity) h2 r)) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  exact le_of_eq (by congr 1; ring)

lemma ballPart_smooth (w : Window) (hb : 0 < β) (hη : 0 < η)
    (μ : ℝ) (z : Plane) (R : ℝ) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun x => (ballPart w β μ η (population x) z R).toReal)
      (localSet η z R k) := by
  let p : Period := ⟨4*|R|+4*η+1,0,by positivity⟩
  have hp : 4*R < p.L := by unfold p; dsimp; linarith [le_abs_self R]
  have hη' : 4*η < p.L := by unfold p; dsimp; linarith [abs_nonneg R]
  let f : Args k → Config → ℝ := freeKernel w β η p z R
  have m (x) : Measurable (f x) := freeKernel_meas w hb η hp z x
  have h1 : ContDiffOn ℝ ∞ (fun x => ∫ T, f x T ∂ballLaw w β μ z R) (localSet η z R k) := by
    refine smooth_integral_on (local_open _ _ _ _) (fun x _ => (m x).aestronglyMeasurable)
      (Eventually.of_forall (freeKernel_smooth w hb hη hp hη' z)) ?_
    intro j
    obtain ⟨a,h⟩ := freeKernel_bound w hb hη hp hη' z k j
    exact ⟨_,ball_moment w hb μ a z R,Eventually.of_forall h⟩
  refine h1.congr fun x hx => ?_
  rw [ballPart_eq w hb μ η hp (pop_inj hη hx.1) (local_inside hx)]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (freeKernel_nonneg w β η p z R x)) (m x).aestronglyMeasurable).symm

end Orient.Thin
