import Orient.Thin.FreeKernel

/-! Local differentiation majorants for the free-space integral. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ENNReal ContDiff
namespace Orient.Thin
variable {p : Period} {β η R : ℝ} {k : ℕ} {x : Args k} {z : Plane}

def localSet (η : ℝ) (z : Plane) (R : ℝ) (k : ℕ) :=
  {x : Args k | ∀ i j, i ≠ j → η < ‖x i-x j‖} ∩ {x | ∀ i, dist (x i) z < R-2}

lemma local_open (η : ℝ) (z : Plane) (R : ℝ) (k : ℕ) : IsOpen (localSet η z R k) := by
  refine (plane_open η k).inter ?_
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt ((continuous_apply i).dist continuous_const) continuous_const

lemma local_inside (h : x ∈ localSet η z R k) : Inside (population x) z R := by
  intro y hy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  exact h.2 i

lemma local_sector (h : x ∈ localSet η z R k) (hp : 4*R < p.L) : x ∈ sectorSet η p k := by
  intro i j hij
  rw [flat_ball hp ((local_inside h).mem (pop_mem x i)) ((local_inside h).mem (pop_mem x j))]
  exact h.1 i j hij

lemma ball_moment (w : Window) (hb : 0 < β) (μ a : ℝ) (z : Plane) (R : ℝ) :
    Integrable (fun T => Real.exp (a * (ballSites z R T).card)) (ballLaw w β μ z R) := by
  let B := Metric.ball z R
  have hB : MeasurableSet B := measurableSet_ball
  have he (T : Config) : (T.meas B).toReal = (ballSites z R T).card := by
    rw [Config.meas_apply _ hB,inter_comm,Measure.count_apply_finite _
      (finite_inside Metric.isBounded_ball T),ENNReal.toReal_natCast]
    rfl
  have hm : Measurable (fun T => Real.exp (a * (ballSites z R T).card)) := by
    simp_rw [← he]
    exact (((Measure.measurable_coe hB).comp Config.measurable_meas).ennreal_toReal.const_mul a).exp
  refine (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mp ?_
  have hn : 2 < w.n := by linarith [w.hn]
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp
    (show Bornology.IsBounded B from Metric.isBounded_ball)
  obtain ⟨j,hj⟩ := exists_nat_ge r
  have hZ := zq_ne_top hn w.hm hb.le (μ+a/β) (hr.trans (ball_subset_box hj))
    (ξ := emp) (fun a => by rw [nb_emp]; simp)
  rw [ballLaw,lintegral_withDensity_eq_lintegral_mul _ (ballWeight_meas _ _ _) hm.ennreal_ofReal]
  refine ne_top_of_le_ne_top hZ (lintegral_mQ_mono hB
    ((ballWeight_meas w β μ).mul hm.ennreal_ofReal) (measurable_gw' _ _ _ _ _) ?_)
  intro N y hi hy
  have hc : (ballSites z R (cf y)).card = N := by
    have h : ballSites z R (cf y) = Finset.univ.image y := by
      ext u
      exact mem_clip.trans (by
        rw [Finset.mem_image]
        simp only [Finset.mem_univ,true_and]
        exact and_iff_left_of_imp fun hu => range_subset_iff.mpr hy hu)
    rw [h,Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
  rw [Pi.mul_apply,ballWeight,ex,hc,hamT_cf hn w.hm _ _ hi,gw_cf hn w.hm _ _ _ hi,
    gWeight_eq hn w.hm (fun a => by rw [nb_emp]; simp),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp]
  unfold Exp.ham
  exact le_of_eq (by field_simp; ring)

lemma free_pair_jet (w : Window) (hb : 0 < β) (R : ℝ) (j : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ {k : ℕ} (i : Fin k) (y : Plane) (x : Args k), ‖x i-y‖ ≤ 2*R →
      Jet j 1 (fun t => Real.exp (-b) * boltzmann w.m w.n β (t i-y)) x := by
  have hs := boltzmann_smooth w.hn w.hm hb
  choose C hC using fun n : ℕ => (isCompact_closedBall (0 : Plane) (2*R)).exists_bound_of_continuousOn
    (hs.continuous_iteratedFDeriv (m := n) (by simp)).continuousOn
  let b := 1 + ∑ n ∈ Finset.range (j+1), |C n|
  have h0 : 0 < b := by unfold b; positivity
  refine ⟨b,h0,fun {k} i y x hxy => ?_⟩
  let f := fun z => boltzmann w.m w.n β (z-y)
  have hf : ContDiff ℝ ∞ f := hs.comp (contDiff_id.sub contDiff_const)
  let π : Args k →L[ℝ] Plane := ContinuousLinearMap.proj i
  have hπ : ‖π‖ ≤ 1 := π.opNorm_le_bound zero_le_one fun z => by
    rw [one_mul]; exact norm_le_pi_norm z i
  have hd : ContDiff ℝ ∞ (f ∘ π) := hf.comp π.contDiff
  refine ⟨contDiff_const.mul hd,fun r hr => ?_⟩
  change ‖iteratedFDeriv ℝ r (Real.exp (-b) • (f ∘ π)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hd.contDiffAt.of_le (by simp)),norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_neg,one_pow,
    inv_mul_le_iff₀ (Real.exp_pos _),mul_one,π.iteratedFDeriv_comp_right hf _ (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun _ _ => hπ))).trans ?_)
  unfold f
  rw [iteratedFDeriv_comp_sub]
  have h1 : C r ≤ b := (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun n => |C n|) (fun n _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))).trans (le_add_of_nonneg_left zero_le_one))
  exact (hC r _ (mem_closedBall_zero_iff.mpr hxy)).trans
    (h1.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp b)))

def freeNormal (w : Window) (β η b : ℝ) (p : Period) (Y : Sites) (x : Args k) :=
  (∏ i, ∏ y ∈ Y, Real.exp (-b) * boltzmann w.m w.n β (x i-y)) *
    ordered η p (k+Y.card) Finset.univ (wrapSet p Y) x

lemma freeKernel_eq (w : Window) (β b : ℝ) (hη : 0 < η) (hp : 4*R < p.L)
    (hx : x ∈ localSet η z R k) (T : Config) :
    freeKernel w β η p z R x T = Real.exp ((k : ℝ)*((ballSites z R T).card*b)) *
      freeNormal w β η b p (ballSites z R T) x := by
  let Y := ballSites z R T
  have hy : InjOn p.fold (Y : Set Plane) :=
    (p.small_inj (ball_fit z hp)).mono fun _ h => (mem_clip.mp h).2
  have hi := (separated_nearby hη (local_sector hx hp)).self_of_nhds
  have hY : (wrapSet p Y).card = Y.card := Finset.card_image_iff.mpr hy
  change freeFactors w β Y x * score η p _ (conf (wrapSet p Y)) = _
  rw [score,labelled_sites,sites_conf (wrap_dom _ _),Finset.card_image_of_injective _ hi,
    Finset.card_univ,Fintype.card_fin,hY,ordered_eq η p _ _ _ hi]
  unfold freeFactors freeNormal
  simp only [Finset.prod_mul_distrib,Finset.prod_const,← Real.exp_nat_mul,Finset.card_univ,
    Fintype.card_fin,Y]
  rw [← mul_assoc (Real.exp _),← mul_assoc (Real.exp _),← Real.exp_add,
    show (k : ℝ) * ((ballSites z R T).card*b) + k * ((ballSites z R T).card * -b) = 0 by ring,
    Real.exp_zero,one_mul]

lemma freeNormal_jet (w : Window) (hb : 0 < β) (hη : 0 < η) (hp : 4*R < p.L)
    (hη' : 4*η < p.L) (j : ℕ) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ {k : ℕ} {x : Args k}, x ∈ localSet η z R k →
      ∀ T, Jet j (((k : ℝ)+C)*(ballSites z R T).card)
        (freeNormal w β η b p (ballSites z R T)) x := by
  obtain ⟨b,hb',he⟩ := free_pair_jet w hb R j
  obtain ⟨C,hC,ho⟩ := ordered_jet hη j
  refine ⟨b,C,hb',hC,fun {k x} hx T => ?_⟩
  let Y := ballSites z R T
  have hy : (Y : Set Plane) ⊆ Metric.ball z R := fun _ h => (mem_clip.mp h).2
  have heq : (wrapSet p Y).card = Y.card :=
    Finset.card_image_iff.mpr ((p.small_inj (ball_fit z hp)).mono hy)
  have hf (i : Fin k) : Jet j (1 * Y.card) (fun t =>
      ∏ y ∈ Y, Real.exp (-b) * boltzmann w.m w.n β (t i-y)) x := by
    refine Jet.product Y zero_le_one (F := fun y (t : Args k) =>
      Real.exp (-b) * boltzmann w.m w.n β (t i-y)) fun y hym => he i y x ?_
    rw [← dist_eq_norm]
    have hd := dist_triangle (x i) z y
    rw [dist_comm z y] at hd
    linarith [hx.2 i,Metric.mem_ball.mp (hy hym)]
  have h1 := Jet.product (Finset.univ : Finset (Fin k)) (by positivity : 0 ≤ 1*(Y.card : ℝ))
    (F := fun i (t : Args k) => ∏ y ∈ Y, Real.exp (-b) * boltzmann w.m w.n β (t i-y))
    (fun i _ => hf i)
  have h2 := ho p hη' (local_sector hx hp) (k+Y.card) Finset.univ (wrapSet p Y) (by simp [heq])
  have h3 := h1.mul h2 (by positivity)
  rw [heq,Finset.card_univ,Fintype.card_fin,
    show 1 * (Y.card : ℝ) * k + C * Y.card = (k+C)*Y.card by ring] at h3
  exact h3

end Orient.Thin
