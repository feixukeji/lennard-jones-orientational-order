import Orient.Thin.Absorb
import Orient.Thin.Mecke

noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin
variable {p : Period} {η β μ M C D K H : ℝ} {w : Window} {k : ℕ}
  {x : Fin k → Plane} {i : Fin k} {u : Plane} {X Y : Sites}

def variation (w : Window) (β η : ℝ) (p : Period) (x : Fin k → Plane)
    (i : Fin k) (u : Plane) (T : Config) :=
  deriv (fun t => kernel w β η p Finset.univ (move x i u t) T) 0

lemma variation_meas (h : Regime w p β μ η M) (hx : x ∈ sectorSet η p k)
    (i : Fin k) (u : Plane) : Measurable (variation w β η p x i u) := by
  have hb : 0 < β := by linarith [h.hb]
  have hp : 4*η < p.L := by linarith [h.hp,h.hs]
  let f := fun t T => kernel w β η p Finset.univ (move x i u t) T
  have hm (t) : Measurable (f t) := kernel_meas w h.hp hb η _ _
  refine measurable_of_tendsto_metrizable' (atTop : Filter ℝ)
    (f := fun a T => a • (f a⁻¹ T - f 0 T)) (fun a => ((hm _).sub (hm _)).const_smul a) ?_
  apply tendsto_pi_nhds.mpr
  intro T
  have hd : DifferentiableAt ℝ (fun t => f t T) 0 := by
    have h0 : move x i u 0 ∈ sectorSet η p k := by rwa [move_zero]
    exact ((kernel_smooth w h.hp hb h.hη hp Finset.univ T).contDiffAt
      ((sector_open η p k).mem_nhds h0)).differentiableAt (by simp) |>.comp 0 (move_diff _ _ _)
  simpa only [smul_eq_mul,mul_one,zero_add,f,variation,fderiv_apply_one_eq_deriv] using
    hd.hasFDerivAt.lim_real 1

lemma variation_marked (hr : Reserve w η K) (hc : GradCosts w η C D)
    (h : Regime w p β μ η M) (hx : x ∈ sectorSet η p k)
    (i : Fin k) (hu : ‖u‖ ≤ 1) (hy : Admissible p (labels p x) Y) :
    ENNReal.ofReal (p.weight w.m w.n β μ (conf Y)) *
      ENNReal.ofReal |variation w β η p x i u (conf Y)| ≤
      ∑ y ∈ Y, markBound w β μ η (feeConst C D K) p (labels p x) (x i) y (conf (Y.erase y)) := by
  let X := labels p x
  have hX := labels_dom p x
  have hw : 0 < p.weight w.m w.n β μ (conf Y) := Real.exp_pos _
  have hi := (separated_nearby h.hη hx).self_of_nhds
  have he : (labelled p x Finset.univ) = conf X := rfl
  have hh : hard η p X ≠ 0 := hard_labels h.hη hx _
  by_cases ha : Anchored η p X Y
  case neg =>
    have hq : priority η p X Y = 0 := by
      by_contra e; exact ha (reject_anchor h.hη _ rfl e)
    have hmin : IsLocalMin (fun t => kernel w β η p Finset.univ (move x i u t) (conf Y)) 0 := by
      have e : kernel w β η p Finset.univ x (conf Y) = 0 := by
        rw [kernel,he,score,sites_conf hX,sites_conf hy.1]
        exact mul_eq_zero_of_right _ hq
      exact Eventually.of_forall fun t => by
        simp only [move_zero,e]; exact kernel_nonneg _ _ _ _ _ _ _
    rw [variation,hmin.deriv_eq_zero,abs_zero,ENNReal.ofReal_zero,mul_zero]
    exact zero_le
  have hY : OnTorus p Y := hy.1
  have hd : Disjoint (p.central (conf Y)) (p.central (labelled p x Finset.univ)) := by
    rw [he,hY.central,hX.central]
    exact disjoint_left.mpr fun _ h1 h2 => Finset.disjoint_left.mp hy.2 h2 h1
  have h1 : p.weight w.m w.n β μ (conf Y) * factors w.m w.n β p Finset.univ (conf Y) x =
      Real.exp (-β * siteCost w p μ X Y) := by
    rw [← ratio_eq h.hp (by linarith [w.hn]) w.hm β μ hi hd,he,← conf_union,p.weight_action,
      p.weight_action,← Real.exp_sub,siteCost,mul_sub]
  rw [← ENNReal.ofReal_mul hw.le]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (hc.kernel_move h hx i hu hy) hw.le)).trans ?_
  rw [← mul_assoc,h1,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_le_sum fun y hY => ?_
    rw [← mul_assoc]
    exact fee_absorbed hr hc h hX hh (label_mem p x i) hy hY ha
  · intro y _
    have h2 := hc.rate_nonneg (by linarith [h.hb] : 0 < β) p (x i) y
    have h3 := hc.2.1
    have h4 := envelope_nonneg w.n p (x i-y)
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (add_nonneg h2 (mul_nonneg h3.le h4))
      (priority_bounds _ _ _ _).1)

lemma markBound_meas (w : Window) (β μ η H : ℝ) (p : Period) (X : Sites) (a : Plane) :
    Measurable (Function.uncurry (markBound w β μ η H p X a)) := by
  have he : Measurable fun z : Plane × Config => envelope w.n p (a-z.1) :=
    Measurable.tsum fun _ => (measurable_kd _).comp ((measurable_const.sub measurable_fst).add_const _)
  have hw : Measurable fun z : Plane × Config => wx w.m w.n (p.lift z.2) z.1 :=
    (measurable_wx2 _ _).comp ((p.measurable_lift.comp measurable_snd).prodMk measurable_fst)
  exact (he.const_mul _).ennreal_ofReal.mul (((hw.const_mul _).exp.ennreal_ofReal).mul
    ((integrand_meas w β μ η p (conf X)).comp measurable_snd))

def gradConst (w : Window) (H : ℝ) := H * (∫ y, kd w.n y) * Real.exp 1

lemma markBound_int (h : Regime w p β μ η M) (hX : OnTorus p X) (hh : hard η p X ≠ 0)
    (hH : 0 ≤ H) (a : Plane) :
    (∫⁻ y in p.domain, ∫⁻ S, markBound w β μ η H p X a y S ∂mQ p.domain) ≤
      ENNReal.ofReal (gradConst w H * Real.exp (-β)) * part w β μ η p (conf X) := by
  have h0 : 0 < β := by linarith [h.hb]
  let Z := part w β μ η p (conf X)
  let v := fun y => ENNReal.ofReal (H * Real.exp (-β) * envelope w.n p (a-y))
  have hu (y) : (∫⁻ S, markBound w β μ η H p X a y S ∂mQ p.domain) ≤ v y * (ex 1 * Z) := by
    obtain ⟨g,hg⟩ := h.tests y
    unfold markBound
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right (le_trans (lintegral_mono fun T =>
      mul_le_mul_left (hg.mult_field h.hp T) _) ?_) _
    exact (h.field_moment hX hh hg).trans (mul_le_mul_left
      (ex_mono (Real.exp_le_one_iff.mpr (by linarith))) _)
  refine (lintegral_mono hu).trans ?_
  obtain ⟨ht,he⟩ := envelope_test h.hp (by linarith [w.hn] : 2 < w.n) a
  have mv : Measurable v := (ht.meas.const_mul _).ennreal_ofReal
  rw [lintegral_mul_const _ mv]
  have hv : ∫⁻ y in p.domain, v y = ENNReal.ofReal (H * Real.exp (-β) * (∫ y, kd w.n y)) := by
    unfold v
    rw [← ofReal_integral_eq_lintegral_ofReal (ht.int.const_mul _) (Eventually.of_forall
      fun y => mul_nonneg (by positivity) (ht.nonneg y)),integral_const_mul,he]
  rw [hv,← mul_assoc,ex,← ENNReal.ofReal_mul (mul_nonneg (by positivity)
    (integral_nonneg fun y => (kd_pos _ y).le))]
  unfold gradConst
  exact le_of_eq (by congr 2; ring)

end Orient.Thin
