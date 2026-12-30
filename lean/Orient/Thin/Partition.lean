import Orient.Thin.Mean

/-! Control the logarithmic correction itself by the volume accessible to
rejected points. In particular the bound is independent of the period. -/
noncomputable section
open MeasureTheory Set Filter LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin

variable {p : Period} {β μ η : ℝ}

def accessible (p : Period) (η : ℝ) (X : Sites) :=
  ⋃ x ∈ X, p.fold '' Metric.ball x (2*η)

lemma measurable_accessible (p : Period) (η : ℝ) (X : Sites) :
    MeasurableSet (accessible p η X) :=
  Finset.measurableSet_biUnion _ fun _ _ => p.measurable_image measurableSet_ball

lemma accessible_sub (p : Period) (η : ℝ) (X : Sites) : accessible p η X ⊆ p.domain := by
  intro y hy
  obtain ⟨_,_,x,_,rfl⟩ := mem_iUnion₂.mp hy
  exact p.fold_mem x

def ballVol (η : ℝ) := (volume (Metric.ball (0 : Plane) (2*η))).toReal

lemma accessible_volume (hp : 4 < p.L) (hη : η ≤ 1) (X : Sites) :
    (volume (accessible p η X)).toReal ≤ X.card * ballVol η := by
  let B := Metric.ball (0 : Plane) (2*η)
  have h (x : Plane) : volume (p.fold '' Metric.ball x (2*η)) = volume B := by
    have hs : p.SmallWindow (Metric.ball x (2*η)) := by
      intro a ha b hb
      rw [← dist_eq_norm]
      have h := dist_triangle a x b
      rw [dist_comm x b] at h
      linarith [Metric.mem_ball.mp ha,Metric.mem_ball.mp hb]
    have h := (p.preserving measurableSet_ball hs).measure_preimage
      MeasurableSet.univ.nullMeasurableSet
    rw [preimage_univ,Measure.restrict_apply_univ,Measure.restrict_apply_univ] at h
    exact h.symm.trans (Measure.addHaar_ball_center _ _ _)
  have hv : volume B ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have h1 := measure_biUnion_finset_le (μ := volume) X
    (fun x => p.fold '' Metric.ball x (2*η))
  simp only [h,Finset.sum_const,nsmul_eq_mul] at h1
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top X.card) hv) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h2

lemma anchored_mem {X Y : Sites} (ha : Anchored η p X Y) {y : Plane}
    (hy : y ∈ Y) (hd : y ∈ p.domain) : y ∈ accessible p η X := by
  obtain ⟨x,hx,he⟩ := ha y hy
  obtain ⟨v,hv⟩ := exists_lt_of_ciInf_lt (f := fun v => ‖y-x+p.shift v‖) he
  refine mem_iUnion₂.mpr ⟨x,hx,y+p.shift v,?_,(p.fold_add y v).trans (p.fold_id hd)⟩
  rw [Metric.mem_ball,dist_eq_norm,show y+p.shift v-x=y-x+p.shift v by abel]
  exact hv

lemma avoid (X : Sites) (N : ℕ) : ∀ᵐ x : Fin N → Plane, ∀ i, x i ∉ X := by
  have h : ∀ᵐ y : Plane, y ∉ X := by
    rw [ae_iff]
    simpa using X.finite_toSet.measure_zero volume
  rw [volume_pi]
  exact ae_all_iff.mpr fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => (volume : Measure Plane)) i).ae h

lemma part_upper (w : Window) (hr : Repels w η) (hp : 4 < p.L)
    (hb : 0 ≤ β) (hμ : μ ≤ w.hi) (hη : 0 < η) (hη' : η ≤ 1)
    {S : Config} (hs : S.val ⊆ p.domain) (hh : hard η p (sites p S) ≠ 0) :
    part w β μ η p S ≤ ENNReal.ofReal
      (Real.exp ((sites p S).card * ballVol η * Real.exp (-2*β))) := by
  let X := sites p S
  let A := accessible p η X
  have hA := measurable_accessible p η X
  have hV : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top p.bounded_domain.measure_lt_top.ne (measure_mono (accessible_sub _ _ _))
  let v := ((volume A).toReal * Real.exp (-2*β))
  have hv : 0 ≤ v := by unfold v; positivity
  have h (N : ℕ) : lI (Fin N) p.domain (integrand w β μ η p S) ≤ ENNReal.ofReal (v ^ N) := by
    let a := ENNReal.ofReal (Real.exp ((N : ℝ)*(-2*β)))
    have he : (∫⁻ x in lb (Fin N) p.domain, (lb (Fin N) A).indicator (fun _ => a) x) =
        ENNReal.ofReal (v ^ N) := by
      have hsub : lb (Fin N) A ⊆ lb (Fin N) p.domain :=
        fun x hx => mem_lb.mpr fun i => accessible_sub _ _ _ (mem_lb.mp hx i)
      rw [lintegral_indicator (measurableSet_lb _ hA),Measure.restrict_restrict
        (measurableSet_lb _ hA),inter_eq_left.mpr hsub,setLIntegral_const]
      unfold lb a v
      rw [volume_pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Real.exp_nat_mul,
        mul_pow,ENNReal.ofReal_mul (by positivity),mul_comm,
        ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hV]
    rw [← he]
    refine lintegral_mono_ae ?_
    rw [ae_restrict_iff' (measurableSet_lb (Fin N) p.measurable_domain)]
    filter_upwards [ae_injective N,avoid X N] with x hi hx hxD
    have hd := mem_lb.mp hxD
    let T := cf x
    let Y := sites p T
    have ht : T.val ⊆ p.domain := range_subset_iff.mpr hd
    have hc : Y.card = N := by
      unfold Y T
      rw [sites_cf hd,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]
    have hd' : Disjoint X Y := by
      rw [Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨i,rfl⟩ := (mem_sites.mp hy').1
      exact hx i hy
    by_cases hq : score η p S T = 0
    · change integrand w β μ η p S T ≤ _
      rw [integrand,hq,mul_zero,ENNReal.ofReal_zero]
      exact zero_le
    have ha : Anchored η p X Y := reject_anchor hη _ rfl hq
    have he := deletion_cost w hr hp hμ hη hη' hh ha hd' (by
      intro y hy
      rcases Finset.mem_union.mp hy with h|h <;> exact (mem_sites.mp h).2)
    rw [conf_union,conf_sites hs,conf_sites ht,hc] at he
    have hm : x ∈ lb (Fin N) A := mem_lb.mpr fun i =>
      anchored_mem ha (mem_sites.mpr ⟨mem_range_self i,hd i⟩) (hd i)
    rw [indicator_of_mem hm]
    change integrand w β μ η p S T ≤ a
    unfold integrand a
    refine ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_right
      (div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (reject_bounds _ _ _ _ _ rfl).2).trans ?_)
    change p.weight w.m w.n β μ (jn S T) / p.weight w.m w.n β μ S ≤ _
    rw [p.weight_action,p.weight_action,← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left he hb])
  have e : ∑' N : ℕ, v ^ N / N.factorial = Real.exp v := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [part,lintegral_mQ (integrand_meas _ _ _ _ _ _)]
  calc
    _ ≤ ∑' N : ℕ, ENNReal.ofReal (v ^ N / N.factorial) := by
      refine ENNReal.tsum_le_tsum fun N => ?_
      rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,ENNReal.div_eq_inv_mul]
      exact mul_le_mul_right (h N) _
    _ = ENNReal.ofReal (Real.exp v) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => by positivity)
        (Real.summable_pow_div_factorial v),e]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (accessible_volume hp hη' X) (Real.exp_pos _).le))

lemma hard_pos (hη : 0 < η) {X : Sites}
    (h : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → η < d p x y) : 0 < hard η p X := by
  refine Real.sqrt_pos_of_pos (Finset.prod_pos fun x hx => Finset.prod_pos fun y hy => ?_)
  obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
  have he := div_pos (sub_pos.mpr (h x hx y hy hne.symm)) hη
  have h1 : 0 < stepFn ((d p x y - η)/η) := by
    rw [stepFn,ite_eq_left he]; exact Real.exp_pos _
  exact div_pos h1 (add_pos_of_pos_of_nonneg h1 (nonneg_step _))

theorem correction_bound (w : Window) (hr : Repels w η) (hp : 4 < p.L)
    (hb : 0 ≤ β) (hμ : μ ≤ w.hi) (hη : 0 < η) (hη' : η ≤ 1)
    (V : Config → ℝ) {X : Cloud} (hx : separated (some p) η X) :
    0 ≤ correction w β μ η V (some p) X ∧
    correction w β μ η V (some p) X ≤ X.card * ballVol η * Real.exp (-2*β) := by
  let S := p.base (points X)
  have hs : S.val ⊆ p.domain := inter_subset_right
  have he : sites p S ⊆ X.image Prod.fst := by
    intro x h
    obtain ⟨a,ha,hx⟩ := (mem_sites.mp h).1.1
    exact Finset.mem_image.mpr ⟨a,ha,hx⟩
  have hh : 0 < hard η p (sites p S) := by
    refine hard_pos hη ?_
    intro x h y h' hne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (he h)
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (he h')
    exact hx a ha b hb (fun e => hne (congrArg Prod.fst e))
  have ht := part_upper w hr hp hb hμ hη hη' hs hh.ne'
  have h0 := part_ge_one w β μ η p S
  have h1 : 1 ≤ (part w β μ η p S).toReal := by
    simpa using ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht) h0
  rw [correction,← part_base w β μ η p (points X)]
  refine ⟨Real.log_nonneg h1, (Real.log_le_iff_le_exp (zero_lt_one.trans_le h1)).mpr ?_⟩
  refine (ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le ht).trans (Real.exp_le_exp.mpr ?_)
  have hvol : 0 ≤ ballVol η := ENNReal.toReal_nonneg
  gcongr
  exact (Finset.card_le_card he).trans Finset.card_image_le

end Orient.Thin
