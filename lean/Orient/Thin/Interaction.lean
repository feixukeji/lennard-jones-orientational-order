import Orient.Thin.Pair
import Orient.Thin.ScoreBounds
import Orient.Thin.Partition

/-! Factorization on labelled sectors. We can use the unrestricted
periodic measure for the rejected particles, so its mutual interactions
are independent of the differentiation variables. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ENNReal ContDiff
namespace Orient.Thin
variable {p : Period} {m n β μ η : ℝ} {k : ℕ}

lemma central_sum (p : Period) (S : Config) (f : Plane → ℝ) :
    (∑' x : p.central S, f x.val) = ∑ x ∈ sites p S, f x := by
  let _ := (p.central_finite S).fintype
  rw [tsum_fintype]
  exact (Finset.sum_subtype _ (fun x => mem_sites) _).symm

lemma field_eq (hp : 4 < p.L) (hn : 2 < n) (hm : n < m) (S : Config) (x : Plane) :
    wx m n (p.lift S) x = ∑ y ∈ sites p S, fullSum m n p (x-y) := by
  have h := (Exp.summable_iff hn hm _ x).mpr (p.lift_nb hp S hn x)
  have h' := h.comp_injective (p.latticeEquiv S).injective
  unfold Exp.wx
  rw [← (p.latticeEquiv S).tsum_eq, ← central_sum p S (fun y => fullSum m n p (x-y))]
  refine h'.tsum_prod.trans (tsum_congr fun y => ?_)
  unfold fullSum
  conv_rhs => rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
  refine tsum_congr fun v => ?_
  change Gen.V m n (dist x (y.val+p.shift v)) = Gen.V m n ‖x-y.val+p.shift (-v)‖
  rw [dist_eq_norm,p.shift_neg,sub_add_eq_sub_sub,sub_eq_add_neg (x-y.val)]

lemma action_join (hp : 4 < p.L) (hn : 2 < n) (hm : n < m) (μ : ℝ)
    {S T : Config} (h : Disjoint (p.central T) (p.central S)) :
    p.action m n μ (jn S T) = p.action m n μ S + p.action m n μ T +
      p.interaction m n S T := by
  have h1 : p.interaction m n S (jn S T) = p.interaction m n S T + p.interaction m n S S := by
    rw [p.interaction_comm hp hn hm S (jn S T),p.interaction_join m n h,
      p.interaction_comm hp hn hm T S]
  have h2 : p.interaction m n T (jn S T) = p.interaction m n T T + p.interaction m n S T := by
    rw [p.interaction_comm hp hn hm T (jn S T),p.interaction_join m n h]
  unfold Period.action
  rw [p.central_join,ncard_union_eq h (p.central_finite T) (p.central_finite S),
    Nat.cast_add,p.energy_eq hn hm,p.energy_eq hn hm,p.energy_eq hn hm,
    p.interaction_join m n h,h1,h2]
  ring

def factors (m n β : ℝ) (p : Period) (A : Finset (Fin k)) (T : Config) (x : Fin k → Plane) :=
  ∏ i ∈ A, ∏ y ∈ sites p T, pair m n β p (x i-y)

lemma factors_nonneg (m n β : ℝ) (p : Period) (A : Finset (Fin k)) (T : Config) (x) :
    0 ≤ factors m n β p A T x :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => pair_nonneg _ _ _ _ _

lemma factors_eq (hp : 4 < p.L) (hn : 2 < n) (hm : n < m) (β : ℝ)
    {x : Fin k → Plane} (hi : Function.Injective (p.fold ∘ x))
    {A : Finset (Fin k)} {T : Config} (hd : Disjoint (p.central T) (p.central (labelled p x A))) :
    factors m n β p A T x = Real.exp (-β * p.interaction m n (labelled p x A) T) := by
  rw [Period.interaction,central_sum,labelled_sites,Finset.sum_image hi.injOn,Finset.mul_sum,
    Real.exp_sum]
  refine Finset.prod_congr rfl fun i hA => ?_
  rw [Function.comp_apply,p.periodic_wx,field_eq hp hn hm,Finset.mul_sum,Real.exp_sum]
  refine Finset.prod_congr rfl fun y hy => ?_
  have he : ¬∃ v, x i-y+p.shift v = 0 := by
    rintro ⟨v,hv⟩
    have e : x i + p.shift v = y := by
      rw [← sub_eq_zero,show x i + p.shift v-y = x i-y+p.shift v by abel,hv]
    have ey := congrArg p.fold e
    rw [p.fold_add,p.fold_id (mem_sites.mp hy).2] at ey
    apply disjoint_left.mp hd (mem_sites.mp hy)
    exact ⟨Finset.mem_image.mpr ⟨i,hA,ey⟩,(mem_sites.mp hy).2⟩
  rw [pair,ite_eq_right he]

lemma ratio_eq (hp : 4 < p.L) (hn : 2 < n) (hm : n < m) (β μ : ℝ)
    {x : Fin k → Plane} (hi : Function.Injective (p.fold ∘ x))
    {A : Finset (Fin k)} {T : Config} (hd : Disjoint (p.central T) (p.central (labelled p x A))) :
    p.weight m n β μ (jn (labelled p x A) T) / p.weight m n β μ (labelled p x A) =
      p.weight m n β μ T * factors m n β p A T x := by
  rw [factors_eq hp hn hm β hi hd,p.weight_action,p.weight_action,p.weight_action,
    action_join hp hn hm μ hd,← Real.exp_add,← Real.exp_sub]
  congr 1; ring

def kernel (w : Window) (β η : ℝ) (p : Period) (A : Finset (Fin k)) (x : Fin k → Plane)
    (T : Config) := factors w.m w.n β p A T x * score η p (labelled p x A) T

lemma kernel_nonneg (w : Window) (β η : ℝ) (p : Period) (A : Finset (Fin k)) (x) (T) :
    0 ≤ kernel w β η p A x T :=
  mul_nonneg (factors_nonneg _ _ _ _ _ _ _) (reject_bounds _ _ _ _ _ rfl).1

lemma kernel_meas (w : Window) (hp : 4 < p.L) (hb : 0 < β) (η : ℝ)
    (A : Finset (Fin k)) (x) : Measurable (kernel w β η p A x) := by
  refine Measurable.mul ?_ (score_meas _ _ measurable_const measurable_id)
  have hm := (pair_smooth hp w.hn w.hm hb).continuous.measurable
  exact Finset.measurable_fun_prod A fun i _ =>
    sites_prod p measurable_id (f := fun _ y => pair w.m w.n β p (x i-y))
      (hm.comp (measurable_const.sub measurable_snd)) fun _ _ => pair_nonneg _ _ _ _ _

lemma ae_disjoint (p : Period) (S : Config) :
    ∀ᵐ T ∂mQ p.domain, Disjoint (p.central T) (p.central S) := by
  have h : MeasurableSet {T : Config | Disjoint (p.central T) (p.central S)} := by
    have m := exists_point (p := fun _ y => y ∈ p.central S) p.measurable_base
      (measurable_snd (p.central_finite S).measurableSet)
    convert m.compl using 1
    ext T
    simp only [mem_ofPred_eq,mem_compl_iff,disjoint_left,not_exists,not_and]
    rfl
  refine ae_iff.mpr ?_
  change mQ p.domain {T : Config | Disjoint (p.central T) (p.central S)}ᶜ = 0
  rw [← lintegral_indicator_one h.compl,lintegral_mQ (measurable_one.indicator h.compl)]
  refine ENNReal.tsum_eq_zero.mpr fun N => ?_
  rw [mul_eq_zero]
  right
  refine le_zero_iff.mp ?_
  rw [lI,← lintegral_zero (μ := volume.restrict (lb (Fin N) p.domain))]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae (avoid (sites p S) N)] with x hx
  have hd : Disjoint (p.central (cf x)) (p.central S) := by
    rw [disjoint_left]
    rintro _ ⟨⟨i,rfl⟩,_⟩ hs
    exact hx i (mem_sites.mpr hs)
  rw [indicator_of_notMem (not_not.mpr hd)]

lemma part_eq_integral (w : Window) (hp : 4 < p.L) (hb : 0 < β) (μ η : ℝ)
    {x : Fin k → Plane} (hi : Function.Injective (p.fold ∘ x)) (A : Finset (Fin k)) :
    part w β μ η p (labelled p x A) =
      ∫⁻ T, ENNReal.ofReal (kernel w β η p A x T) ∂p.raw w.m w.n β μ := by
  have hn : 2 < w.n := by linarith [w.hn]
  rw [Period.raw,lintegral_withDensity_eq_lintegral_mul _
    (p.measurable_weight hn w.hm β μ).ennreal_ofReal (kernel_meas w hp hb η A x).ennreal_ofReal]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_disjoint p (labelled p x A)] with T hT
  simp only [integrand,ratio_eq hp hn w.hm β μ hi hT,Pi.mul_apply,kernel,mul_assoc]
  exact ENNReal.ofReal_mul (Real.exp_pos _).le

end Orient.Thin
