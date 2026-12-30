import Orient.Thin.Tensor

noncomputable section
open MeasureTheory LJ Finset
open scoped ENNReal Classical
namespace Orient.Thin.Cluster

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : Period}

/- After integrating the nonroots, the second root costs a volume only
when it is distinct from the first. -/
private lemma two_root_edges (hp : 4 < p.L) (a b : ι) {f : ι → ι}
    (hf : Exit f (univ \ {a,b})) :
    (∫⁻ y, edgeProd p f (univ \ {a,b}) y ∂productLaw p ι) ≤
      ENNReal.ofReal (cost ^ Fintype.card ι) * (1 + volume p.domain) * volume p.domain := by
  rw [sdiff_insert, sdiff_singleton_eq_erase] at hf ⊢
  have hcost : ENNReal.ofReal cost ^ ((univ.erase b).erase a).card ≤
      ENNReal.ofReal (cost ^ Fintype.card ι) := by
    rw [← ENNReal.ofReal_pow cost_pos.le]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ cost_one (card_le_univ _))
  have h (y : ι → Plane) :
      lmarginal (fun _ => row p) (univ.erase b) (edgeProd p f ((univ.erase b).erase a)) y ≤
        ENNReal.ofReal (cost ^ Fintype.card ι) * (1 + volume p.domain) := by
    by_cases ha : a ∈ univ.erase b
    · rw [lmarginal_erase _ (edgeProd_meas _ _ _) ha]
      refine (lintegral_mono (fun _ => (integrate_edges hp hf _).trans hcost)).trans ?_
      rw [lintegral_const, row, Measure.restrict_apply_univ]
      exact mul_le_mul_right (le_add_of_nonneg_left zero_le) _
    · rw [erase_eq_of_notMem ha] at hf hcost ⊢
      exact ((integrate_edges hp hf y).trans hcost).trans
        (le_mul_of_one_le_right zero_le (le_add_of_nonneg_right zero_le))
  rw [productLaw, lintegral_eq_lmarginal_univ (0 : ι → Plane),
    lmarginal_erase _ (edgeProd_meas _ _ _) (mem_univ b)]
  refine (lintegral_mono (fun _ => h _)).trans ?_
  rw [lintegral_const, row, Measure.restrict_apply_univ]

private lemma two_root_forest (hp : 4 < p.L) (a b : ι) :
    let n := Fintype.card ι
    let A := ({a,b} : Finset ι)
    (∫⁻ y, ENNReal.ofReal (forestSum (kernel6 p y) A (univ \ A)) ∂productLaw p ι) ≤
      (n : ℝ≥0∞)^n * (ENNReal.ofReal (cost^n) * (1 + volume p.domain) * volume p.domain) := by
  intro n A
  let S := forests A (univ \ A)
  have e (y : ι → Plane) : ENNReal.ofReal (forestSum (kernel6 p y) A (univ \ A)) =
      ∑ f ∈ S, edgeProd p f (univ \ A) y :=
    ENNReal.ofReal_sum_of_nonneg fun _ _ => prod_nonneg fun _ _ => (K6_pos _ _ _).le
  simp_rw [e]
  rw [lintegral_finsetSum S (f := fun f => edgeProd p f (univ \ A))
    (fun _ _ => edgeProd_meas _ _ _)]
  refine (sum_le_card_nsmul _ _ _ (fun f hf =>
    two_root_edges hp a b (mem_forests.mp hf).exits)).trans ?_
  rw [nsmul_eq_mul]
  have hcard : S.card ≤ n^n := by
    simpa only [Fintype.card_fun, n] using card_le_univ S
  exact mul_le_mul_left (by exact_mod_cast hcard) _

end

/- On each piece of the fundamental domain the folded translation is
an ordinary translation. The image pieces also partition the domain. -/
open Set in
private lemma preserving_fold_translate (p : Period) (z : Plane) :
    MeasurePreserving (fun x => p.fold (x + z)) (row p) (row p) := by
  unfold row
  have hf : Measurable fun x => p.fold (x + z) := p.measurable_fold.comp (measurable_id.add_const z)
  refine ⟨hf, ?_⟩
  ext A hA
  rw [Measure.map_apply hf hA, Measure.restrict_apply (hf hA), Measure.restrict_apply hA]
  let U := fun v => {x | x + z - p.shift v ∈ A ∩ p.domain ∧ x ∈ p.domain}
  let V := fun v => {y | y ∈ A ∩ p.domain ∧ y - z + p.shift v ∈ p.domain}
  have mU (v) : MeasurableSet (U v) :=
    (((measurable_id.add_const z).sub_const _) (hA.inter p.measurable_domain)).inter
      p.measurable_domain
  have mV (v) : MeasurableSet (V v) :=
    (hA.inter p.measurable_domain).inter
      (((measurable_id.sub_const z).add_const _) p.measurable_domain)
  have dU : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hi hj => hij (((p.mem_domain_iff (x + z) _).mp hi.1.2).trans
      ((p.mem_domain_iff (x + z) _).mp hj.1.2).symm)
  have dV : Pairwise (Function.onFun Disjoint V) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun y hi hj =>
      hij (p.unique hj.2 hi.2 (v := i) (w := j) (add_right_comm _ _ _)).2
  have eU : (fun x => p.fold (x + z)) ⁻¹' A ∩ p.domain = ⋃ v, U v := by
    ext x
    rw [mem_iUnion]
    constructor
    · exact fun hx => ⟨p.index (x + z), ⟨hx.1, p.fold_mem _⟩, hx.2⟩
    · rintro ⟨v, hv⟩
      obtain rfl := (p.mem_domain_iff (x + z) v).mp hv.1.2
      exact ⟨hv.1.1, hv.2⟩
  have eV : A ∩ p.domain = ⋃ v, V v := by
    ext y
    rw [mem_iUnion]
    refine ⟨fun hy => ⟨-p.index (y - z), hy, ?_⟩, fun ⟨_, h⟩ => h.1⟩
    rw [p.shift_neg, ← sub_eq_add_neg]
    exact p.fold_mem _
  rw [eU, eV, measure_iUnion dU mU, measure_iUnion dV mV]
  refine tsum_congr fun v => ?_
  have e : V v = (fun y => y + (p.shift v - z)) ⁻¹' U v := by
    ext y
    simp only [V, U, Set.mem_preimage, mem_ofPred_eq, ← add_sub_assoc, sub_add_cancel,
      add_sub_cancel_right, sub_add_eq_add_sub]
  rw [e, measure_preimage_add_right]

section
variable {ι : Type} {p : Period}

private def pinShift (p : Period) (z : Plane) (y : ι → Plane) (i : ι) := p.fold (y i + z)

private lemma kernel6_pinShift (p : Period) (z : Plane) (y : ι → Plane) :
    kernel6 p (pinShift p z y) = kernel6 p y := by
  funext i j
  unfold kernel6 pinShift K6
  rw [d_fold_both]
  simp only [d, sepDist, add_sub_add_right_eq_sub]

private lemma measurable_K6_comp (p : Period) {δ : Type} [MeasurableSpace δ] {f g : δ → Plane}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun u => K6 p (f u) (g u) := by
  simpa only [Function.comp_def] using (K6_meas p).comp (hf.prodMk hg)

variable [Fintype ι]

private lemma reach_pinShift_integral (hp : 4 < p.L) (x : Plane) (y : ι → Plane) :
    (∫⁻ z, ENNReal.ofReal (reach p (pinShift p z y) x) ∂row p) ≤
      (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal cost := by
  have e (i : ι) (z : Plane) : K6 p (pinShift p z y i) x = K6 p z (x - y i) := by
    unfold pinShift K6
    rw [d_fold]
    simp only [d, sepDist, show y i + z - x = z - (x - y i) by abel]
  have h (z : Plane) : ENNReal.ofReal (reach p (pinShift p z y) x) ≤
      ∑ i, ENNReal.ofReal (K6 p z (x - y i)) := by
    rw [reach]
    refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
    simp_rw [e]
    exact (ENNReal.ofReal_sum_of_nonneg fun _ _ => (K6_pos _ _ _).le).le
  refine (lintegral_mono h).trans ?_
  rw [lintegral_finsetSum _ (f := fun i z => ENNReal.ofReal (K6 p z (x - y i)))
    (fun _ _ => (measurable_K6_comp p measurable_id measurable_const).ennreal_ofReal)]
  refine (sum_le_card_nsmul _ _ _ (fun _ _ => row_bound hp _)).trans ?_
  rw [card_univ, nsmul_eq_mul]

/- Average the mark over common translations, leaving the invariant
factor in the particle integral. -/
private lemma pin_average (hp : 4 < p.L) (x : Plane) {F : (ι → Plane) → ℝ}
    (mF : Measurable F) (hF : ∀ y, 0 ≤ F y) (hi : ∀ z y, F (pinShift p z y) = F y) :
    (∫⁻ y, ENNReal.ofReal (F y * reach p y x) ∂productLaw p ι) * volume p.domain ≤
      (∫⁻ y, ENNReal.ofReal (F y) ∂productLaw p ι) *
        ((Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal cost) := by
  let H := fun y => ENNReal.ofReal (F y * reach p y x)
  have mR : Measurable (fun y : ι → Plane => reach p y x) :=
    measurable_const.min (measurable_fun_sum _ fun i _ =>
      measurable_K6_comp p (measurable_pi_apply i) measurable_const)
  have mH : Measurable H := (mF.mul mR).ennreal_ofReal
  have mT : Measurable (fun u : Plane × (ι → Plane) => pinShift p u.1 u.2) :=
    Measurable.of_eval fun i => p.measurable_fold.comp
      (((measurable_pi_apply (X := fun _ => Plane) i).comp measurable_snd).add measurable_fst)
  have mHT : Measurable (Function.uncurry fun z y => H (pinShift p z y)) := mH.comp mT
  have he (z : Plane) : (∫⁻ y, H (pinShift p z y) ∂productLaw p ι) =
      ∫⁻ y, H y ∂productLaw p ι := by
    have hm := measurePreserving_pi (fun _ : ι => row p) (fun _ => row p)
      (fun _ => preserving_fold_translate p z)
    exact hm.lintegral_comp mH
  calc
    _ = ∫⁻ z, ∫⁻ y, H (pinShift p z y) ∂productLaw p ι ∂row p := by
      simp_rw [he]
      rw [lintegral_const, row, Measure.restrict_apply_univ]
    _ = ∫⁻ y, ∫⁻ z, H (pinShift p z y) ∂row p ∂productLaw p ι :=
      lintegral_lintegral_swap mHT.aemeasurable
    _ ≤ _ := by
      rw [← lintegral_mul_const _ mF.ennreal_ofReal]
      refine lintegral_mono fun y => ?_
      simp only [H, hi, ENNReal.ofReal_mul (hF y)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (reach_pinShift_integral hp x y) _

end

theorem two_pin_integral {ι : Type} [Fintype ι] [DecidableEq ι]
    {p : Period} (hp : 4 < p.L) (a b : ι) (x : Plane) :
    let n := Fintype.card ι
    let A := ({a,b} : Finset ι)
    (∫⁻ y, ENNReal.ofReal (forestSum (kernel6 p y) A (univ \ A) * reach p y x)
      ∂productLaw p ι) ≤
      ENNReal.ofReal ((n:ℝ)^n * n * cost^(n+1)) * (1 + volume p.domain) := by
  intro n A
  let F := fun y : ι → Plane => forestSum (kernel6 p y) A (univ \ A)
  have mF : Measurable F :=
    measurable_fun_sum _ fun f _ => measurable_fun_prod _ fun i _ =>
      measurable_K6_comp p (measurable_pi_apply i) (measurable_pi_apply (f i))
  have hF (y) : 0 ≤ F y := forest_nonneg (fun _ _ => (K6_pos _ _ _).le) _ _
  have hi (z y) : F (pinShift p z y) = F y := by
    unfold F
    rw [kernel6_pinShift]
  have hv : volume p.domain ≠ 0 := by
    rw [p.domain_eq, (Local.rotP p.angle).symm.measurePreserving.measure_preimage
      (Local.measurableSet_fdom _).nullMeasurableSet, Local.volume_fdom_eq p.pos]
    exact (ENNReal.ofReal_pos.mpr (Local.cv_pos p.pos)).ne'
  apply (ENNReal.mul_le_mul_iff_left hv p.bounded_domain.measure_lt_top.ne).mp
  refine (pin_average hp x mF hF hi).trans ?_
  refine (mul_le_mul_left (two_root_forest hp a b) _).trans ?_
  have hc := cost_pos
  rw [pow_succ, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg n),
    ENNReal.ofReal_natCast]
  exact le_of_eq (by ac_rfl)

end Orient.Thin.Cluster
