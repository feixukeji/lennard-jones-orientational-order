import Orient.Thin.FreeLimit

/-! A fixed ball representation of the free-space correction. A large
auxiliary period is used only for the ordering factor; all distances
appearing in that factor are the ordinary Euclidean ones. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ENNReal ContDiff
namespace Orient.Thin
variable {p : Period} {η β μ R : ℝ} {w : Window} {k : ℕ}
  {x : Args k} {z : Plane} {X Y : Sites}

def population (x : Args k) := Finset.univ.image x

lemma pop_mem (x : Args k) (i : Fin k) : x i ∈ population x := Finset.mem_image_of_mem _ (Finset.mem_univ i)

lemma pop_labels (p : Period) (x : Args k) :
    wrapSet p (population x) = labels p x := Finset.image_image

lemma pop_apart (hx : ∀ i j, i ≠ j → η < ‖x i-x j‖) : Apart η (population x) := by
  intro a ha b hb hne
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
  exact hx i j fun e => hne (congrArg x e)

lemma pop_inj (hη : 0 < η) (hx : ∀ i j, i ≠ j → η < ‖x i-x j‖) :
    Function.Injective x := by
  intro i j he
  by_contra hne
  have h := hx i j hne
  rw [he,sub_self,norm_zero] at h
  exact hη.not_ge h.le

def freeFactors (w : Window) (β : ℝ) (Y : Sites) (x : Args k) :=
  ∏ i, ∏ y ∈ Y, boltzmann w.m w.n β (x i-y)

lemma free_split (m n μ : ℝ) (hd : Disjoint X Y) :
    freeAction m n μ (X ∪ Y) - freeAction m n μ X =
      freeAction m n μ Y + ∑ x ∈ X, ∑ y ∈ Y, Gen.V m n ‖x-y‖ := by
  have he : (∑ x ∈ Y, ∑ y ∈ X, Gen.V m n ‖x-y‖) =
      ∑ y ∈ X, ∑ x ∈ Y, Gen.V m n ‖y-x‖ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [norm_sub_rev]
  simp only [freeAction,Finset.sum_union hd,Finset.sum_add_distrib,
    Finset.card_union_of_disjoint hd,Nat.cast_add,he]
  ring

lemma freeFactors_eq (w : Window) (β : ℝ) (hi : Function.Injective x)
    (hd : Disjoint (population x) Y) :
    freeFactors w β Y x =
      Real.exp (-β * ∑ a ∈ population x, ∑ y ∈ Y, Gen.V w.m w.n ‖a-y‖) := by
  rw [population,Finset.sum_image hi.injOn,Finset.mul_sum,Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Real.exp_sum]
  refine Finset.prod_congr rfl fun y hy => ?_
  exact ite_eq_right (sub_ne_zero.mpr (fun e : x i = y => Finset.disjoint_left.mp hd
    (pop_mem x i) (e.symm ▸ hy)))

lemma free_ham (m n μ : ℝ) (Y : Sites) :
    hamT m n μ emp (conf Y) = freeAction m n μ Y := by
  have e (f : Plane → ℝ) : (∑' a : (conf Y).val, f a.val) = ∑ y ∈ Y, f y := by
    change (∑' a : (Y : Set Plane), f a.val) = _
    rw [tsum_fintype]
    exact (Finset.sum_subtype _ (p := fun a => a ∈ (Y : Set Plane)) (fun _ => Iff.rfl) f).symm
  have he : (conf Y).meas univ = Y.card := by
    rw [Config.meas_apply _ MeasurableSet.univ,univ_inter]
    exact Measure.count_apply_finset _
  have hz (y) : wx m n emp y = 0 := by simp [Exp.wx,emp]
  have h (y) : wx m n (conf Y) y = ∑ a ∈ Y, Gen.V m n ‖y-a‖ := by
    unfold Exp.wx
    rw [e (fun a => Gen.V m n (dist y a))]
    simp only [dist_eq_norm]
  rw [hamT,e,e,he,ENNReal.toReal_natCast]
  simp only [h,hz,Finset.sum_const_zero,add_zero,freeAction]
  ring

def ballWeight (w : Window) (β μ : ℝ) (T : Config) :=
  ex (-β * hamT w.m w.n μ emp T)

lemma ballWeight_meas (w : Window) (β μ : ℝ) : Measurable (ballWeight w β μ) :=
  ((((measurable_hamT w.m w.n μ).comp (measurable_const.prodMk measurable_id)).const_mul
    (-β)).exp).ennreal_ofReal

def ballLaw (w : Window) (β μ : ℝ) (z : Plane) (R : ℝ) :=
  (mQ (Metric.ball z R)).withDensity (ballWeight w β μ)

def freeKernel (w : Window) (β η : ℝ) (p : Period) (z : Plane) (R : ℝ) (x : Args k) (T : Config) :=
  freeFactors w β (ballSites z R T) x * score η p (labelled p x Finset.univ)
    (carry (Λ := Metric.ball z R) Metric.isBounded_ball p.fold T)

lemma freeKernel_nonneg (w : Window) (β η : ℝ) (p : Period) (z : Plane) (R : ℝ) (x : Args k) (T) :
    0 ≤ freeKernel w β η p z R x T := by
  refine mul_nonneg (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun y _ => ?_)
    (reject_bounds _ _ _ _ _ rfl).1
  unfold boltzmann; split <;> positivity

lemma clip_prod {Λ : Set Plane} (hb : Bornology.IsBounded Λ) (hΛ : MeasurableSet Λ)
    {f : Plane → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) :
    Measurable fun T => ∏ y ∈ clip hb T, f y := by
  let E := {T : Config | ∃ x ∈ (T.inn Λ).val, f x = 0}
  have hE : MeasurableSet E := exists_point (Config.measurable_inn hΛ)
    (measurableSet_eq_fun (hf.comp measurable_snd) measurable_const)
  have e (T : Config) : (∏ y ∈ clip hb T, f y) =
      Eᶜ.indicator (fun S => Real.exp (∑' x : (S.inn Λ).val, Real.log (f x))) T := by
    have eq : T ∈ E ↔ ∃ y ∈ clip hb T, f y = 0 := by
      simp only [E,mem_ofPred_eq,mem_clip,Config.inn_carrier,mem_inter_iff]
    by_cases ha : T ∈ E
    · rw [indicator_of_notMem (not_not.mpr ha)]
      obtain ⟨y,hy,he⟩ := eq.mp ha
      exact Finset.prod_eq_zero hy he
    rw [indicator_of_mem ha,Config.inn_carrier]
    let _ := (finite_inside hb T).fintype
    rw [tsum_fintype,← Finset.sum_subtype (clip hb T) (p := fun y => y ∈ T.val ∩ Λ)
      (fun _ => mem_clip) (fun y => Real.log (f y)),Real.exp_sum]
    exact Finset.prod_congr rfl fun y hy =>
      (Real.exp_log ((hn y).lt_of_ne (Ne.symm fun h => ha (eq.mpr ⟨y,hy,h⟩)))).symm
  simp_rw [e]
  exact (measurable_tsum_conf (Config.measurable_inn hΛ) (g := fun _ x => Real.log (f x))
    (Real.measurable_log.comp (hf.comp measurable_snd))).exp.indicator hE.compl

lemma freeKernel_meas (w : Window) (hb : 0 < β) (η : ℝ) (hp : 4*R < p.L) (z : Plane) (x : Args k) :
    Measurable (freeKernel w β η p z R x) := by
  refine Measurable.mul (Finset.measurable_fun_prod _ fun i _ => ?_)
    (score_meas η p measurable_const (carry_meas Metric.isBounded_ball measurableSet_ball
      p.measurable_fold (p.small_inj (ball_fit z hp))))
  exact clip_prod Metric.isBounded_ball measurableSet_ball
    ((boltzmann_smooth w.hn w.hm hb).continuous.measurable.comp (measurable_const.sub measurable_id))
    (fun _ => by unfold boltzmann; split <;> positivity)

lemma ballPart_eq (w : Window) (hb : 0 < β) (μ η : ℝ) (hp : 4*R < p.L)
    (hi : Function.Injective x) (hin : Inside (population x) z R) :
    ballPart w β μ η (population x) z R =
      ∫⁻ T, ENNReal.ofReal (freeKernel w β η p z R x T) ∂ballLaw w β μ z R := by
  rw [ballLaw,lintegral_withDensity_eq_lintegral_mul _ (ballWeight_meas _ _ _)
    (freeKernel_meas w hb η hp z x).ennreal_ofReal]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_window Metric.isBounded_ball (measurableSet_ball (x := z) (ε := R))
    (population x)] with T hT
  let Y := ballSites z R T
  have hy : (Y : Set Plane) ⊆ Metric.ball z R := fun _ h => (mem_clip.mp h).2
  have hd : Disjoint (population x) Y := hT.2
  have hs := p.small_inj (ball_fit z hp)
  have hq : score η p (labelled p x Finset.univ) (conf (wrapSet p Y)) =
      freePriority η (population x) Y := by
    change priority η p (sites p _) (sites p _) = _
    rw [labelled_sites,sites_conf (wrap_dom _ _)]
    change priority η p (labels p x) (wrapSet p Y) = _
    rw [← pop_labels,priority_wrap η p (hs.mono hin.mem) (hs.mono hy)]
    exact priority_flat η fun _ ha _ hb => flat_ball hp (hy hb) (hin.mem ha)
  have he : hamT w.m w.n μ emp T = freeAction w.m w.n μ Y := by
    rw [← free_ham,show conf Y = T from conf_clip Metric.isBounded_ball hT.1]
  change freeMass w β μ η (population x) Y =
    ex (-β * hamT w.m w.n μ emp T) * ENNReal.ofReal (freeFactors w β Y x *
      score η p (labelled p x Finset.univ) (conf (wrapSet p Y)))
  rw [hq,he,freeFactors_eq w β hi hd,freeMass,free_split _ _ _ hd,mul_add,ex_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le,mul_assoc]
  rfl

end Orient.Thin
