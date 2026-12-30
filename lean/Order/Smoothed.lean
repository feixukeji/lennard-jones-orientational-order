import Orient.Squares
import LJExp.Extend

/-! Corollary 9.1. Translation of the second observable and the two test
functions are independent. All limits use the exterior tail σ-algebra. -/
noncomputable section
open MeasureTheory Filter Topology Set LJ LJ.Local LJ.Exp
open scoped ENNReal
namespace Orient

def smear (φ : Plane → ℝ) (S : Config) := ∑' x : S.val, φ x.val

variable {P : Measure Config} {m n β μ : ℝ} {φ : Plane → ℝ}

lemma mixed_limit (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hP : Exp.IsGibbs m n β μ P)
    {f g : Config → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) (mg : Measurable g)
    (lg : LocalObs g) :
    Tendsto (fun y => ∫ S, f S * tr g y S ∂P) far
      (𝓝 (∫ S, P[f | tail] S * P[g | tail] S ∂P)) := by
  have := hP.prob
  have hs := gibbsStationary _ _ _ _ hn hm hb _ hP
  let v := hf.toLp f
  let w := proj tail_le v
  let u := proj tail_le (hg.toLp g)
  have t : Tendsto (fun y => inner ℝ v (vec hs hg y)) far (𝓝 (inner ℝ w u)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have t := (reverseL2 ext_le ext_anti v).sub_const w
    have tt : Tendsto (fun i => ‖proj (ext_le i) v - w‖ * ‖hg.toLp g‖) atTop (𝓝 0) := by
      simpa [w,tail] using t.norm.mul_const ‖hg.toLp g‖
    obtain ⟨i,hi⟩ := (tt.eventually (gt_mem_nhds hε)).exists
    filter_upwards [outside mg lg i] with y hy
    have my : AEStronglyMeasurable[extField i] (vec hs hg y) P :=
      hy.stronglyMeasurable.aestronglyMeasurable.congr (tr_lp hs hg y).coeFn_toLp.symm
    have he : inner ℝ w u = inner ℝ w (vec hs hg y) := by
      rw [show u = proj tail_le (vec hs hg y) from (proj_tr hn hm hb hP hs hg y).symm,
        ← inner_conj_symm, proj_inner _ _ _ (proj_meas tail_le v), inner_conj_symm]
    rw [dist_eq_norm, he, ← proj_inner (ext_le i) v _ my, ← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans_lt (by rw [vec_norm]; exact hi)
  have e : inner ℝ w u = ∫ S, P[f | tail] S * P[g | tail] S ∂P := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [show w =ᵐ[P] P[f | tail] from hf.condExpL2_ae_eq_condExp (𝕜 := ℝ) tail_le,
      show u =ᵐ[P] P[g | tail] from hg.condExpL2_ae_eq_condExp (𝕜 := ℝ) tail_le] with S a b
    simp only [a,b,RCLike.inner_apply,conj_trivial,mul_comm]
  rw [← e]
  refine t.congr fun y => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, (tr_lp hs hg y).coeFn_toLp] with S a b
  simp only [v,vec,a,b,RCLike.inner_apply,conj_trivial,mul_comm]

private lemma support_bound (hc : HasCompactSupport φ) :
    ∃ R : ℕ, ∀ x, φ x ≠ 0 → ‖x‖ ≤ R := by
  obtain ⟨r,hr⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Plane)
  obtain ⟨R,hR⟩ := exists_nat_ge r
  exact ⟨R,fun x hx => (mem_closedBall_zero_iff.mp (hr (subset_tsupport φ hx))).trans hR⟩

private lemma smear_trace (S : Config) {R : ℕ} (hr : ∀ x, φ x ≠ 0 → ‖x‖ ≤ R) :
    smear φ S = ∑ x ∈ S.trace R, φ x := by
  rw [smear,tsum_subtype,tsum_eq_sum (s := S.trace R) (by
    intro x hx
    by_cases h : x ∈ S.val
    · rw [indicator_of_mem h]
      exact by_contra fun hφ => hx (S.mem_trace.mpr ⟨h,hr x hφ⟩)
    · exact indicator_of_notMem h _)]
  exact Finset.sum_congr rfl fun x hx => indicator_of_mem (S.mem_trace.mp hx).1 _

lemma smear_local (hc : HasCompactSupport φ) : LocalObs (smear φ) := by
  obtain ⟨R,hR⟩ := support_bound hc
  refine ⟨R,fun S T h => ?_⟩
  have e : S.trace R = T.trace R := by
    ext x
    rw [S.mem_trace,T.mem_trace]
    exact and_congr_left (h x)
  rw [smear_trace S hR,smear_trace T hR,e]

lemma smear_meas (h : Continuous φ) : Measurable (smear φ) :=
  Exp.measurable_tsum_conf measurable_id (g := fun _ x => φ x) (h.measurable.comp measurable_snd)

private lemma card_trace (S : Config) (R : ℕ) :
    ((S.trace R).card : ℝ) ≤ ∑ i ∈ boxR R, N (intPt i) S := by
  have cover : Metric.closedBall (0 : Plane) R ⊆ ⋃ i ∈ boxR R, Exp.cell i := by
    intro x hx
    exact mem_iUnion₂.mpr ⟨idx x,mem_box.mp (ball_subset_box le_rfl hx),mem_cell_idx x⟩
  have h := (measure_mono (μ := S.meas) cover).trans
    (measure_biUnion_finset_le (boxR R) Exp.cell)
  have e : S.meas (Metric.closedBall 0 R) = (S.trace R).card := by
    rw [Config.meas_apply _ measurableSet_closedBall,inter_comm]
    have ht : S.val ∩ Metric.closedBall 0 R = (S.trace R : Set Plane) := by
      ext x
      simp only [Finset.mem_coe,S.mem_trace,mem_inter_iff,mem_closedBall_zero_iff]
    rw [ht,Measure.count_apply_finset]
  rw [e] at h
  have fin : ∀ i ∈ boxR R, S.meas (Exp.cell i) ≠ ∞ := fun _ _ => cnt_ne_top S _
  have v := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fin) h
  rw [ENNReal.toReal_natCast, ENNReal.toReal_sum fin] at v
  simp_rw [N_square]
  exact v

lemma smear_lp (hs : Stationary P) (hn : MemLp (N 0) 2 P)
    (h : Continuous φ) (hc : HasCompactSupport φ) : MemLp (smear φ) 2 P := by
  obtain ⟨R,hR⟩ := support_bound hc
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous h
  have cp := (norm_nonneg _).trans (hC 0)
  have a : MemLp (fun S => ∑ i ∈ boxR R, N (intPt i) S) 2 P := by
    refine memLp_finsetSum _ fun i _ => ?_
    simpa only [N,tr_tr] using tr_lp hs hn (intPt i)
  apply (a.const_mul C).mono' (smear_meas h).aestronglyMeasurable
  refine ae_of_all _ fun S => ?_
  rw [smear_trace S hR]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun x _ => hC x)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (card_trace S R) cp

private lemma mean_nonnegative (hs : Stationary P) (hn : Integrable (N 0) P)
    (h : Continuous φ) (hc : HasCompactSupport φ) (h0 : ∀ x, 0 ≤ φ x) :
    (∫ S, smear φ S ∂P) = (∫ S, N 0 S ∂P) * ∫ x, φ x := by
  obtain ⟨R,hR⟩ := support_bound hc
  have pos (S : Config) : 0 ≤ smear φ S := by
    rw [smear_trace S hR]
    exact Finset.sum_nonneg fun _ _ => h0 _
  have hd : density P ≠ ∞ := by
    rw [density_eq]
    have h' := hn.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at h'
    simpa [N_eq,Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (cnt_ne_top _ _)]
      using h'.ne
  have e (S : Config) : ENNReal.ofReal (smear φ S) = ∫⁻ x, ENNReal.ofReal (φ x) ∂S.meas := by
    rw [smear_trace S hR,ENNReal.ofReal_sum_of_nonneg (fun x _ => h0 x),Config.lintegral_meas,
      tsum_subtype S.val (fun x => ENNReal.ofReal (φ x)),tsum_eq_sum (s := S.trace R) (by
        intro x hx
        by_cases h : x ∈ S.val
        · have hx' : φ x = 0 := by_contra fun a => hx (S.mem_trace.mpr ⟨h,hR x a⟩)
          rw [indicator_of_mem h,hx',ENNReal.ofReal_zero]
        · exact indicator_of_notMem h _)]
    exact Finset.sum_congr rfl fun x hx =>
      (indicator_of_mem (S.mem_trace.mp hx).1 (fun x => ENNReal.ofReal (φ x))).symm
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ pos)
    (smear_meas h).aestronglyMeasurable,N_eq,
    integral_toReal (measurable_cnt 0).aemeasurable (ae_of_all _ fun S => (cnt_ne_top S 0).lt_top),
    ← density_eq, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) h.aestronglyMeasurable]
  simp_rw [e]
  rw [intensity_lintegral hs hd h.measurable.ennreal_ofReal, ENNReal.toReal_mul]

lemma smear_mean (hs : Stationary P) (hn : MemLp (N 0) 2 P)
    (h : Continuous φ) (hc : HasCompactSupport φ) :
    (∫ S, smear φ S ∂P) = (∫ S, N 0 S ∂P) * ∫ x, φ x := by
  let f := fun x => max (φ x) 0
  let g := fun x => max (-φ x) 0
  have hf : Continuous f := h.max continuous_const
  have hg : Continuous g := h.neg.max continuous_const
  have cf : HasCompactSupport f := hc.comp_left (g := fun a => max a 0) (max_self _)
  have cg : HasCompactSupport g := hc.neg.comp_left (g := fun a => max a 0) (max_self _)
  have e (x : Plane) : φ x = f x - g x := by unfold f g; grind
  have es (S : Config) : smear φ S = smear f S - smear g S := by
    obtain ⟨R,hR⟩ := support_bound hc
    have a : ∀ x, f x ≠ 0 → ‖x‖ ≤ R := fun x hx =>
      hR x fun h => hx (by simp [f,h])
    have b : ∀ x, g x ≠ 0 → ‖x‖ ≤ R := fun x hx =>
      hR x fun h => hx (by simp [g,h])
    rw [smear_trace S hR,smear_trace S a,smear_trace S b,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => e x
  have ei : (∫ x, φ x) = (∫ x, f x) - ∫ x, g x := by
    rw [← integral_sub (hf.integrable_of_hasCompactSupport cf) (hg.integrable_of_hasCompactSupport cg)]
    exact integral_congr_ae (ae_of_all _ e)
  have := hs.prob
  simp_rw [es]
  rw [integral_sub ((smear_lp hs hn hf cf).integrable one_le_two)
    ((smear_lp hs hn hg cg).integrable one_le_two),
    mean_nonnegative hs (hn.integrable one_le_two) hf cf (fun _ => le_max_right _ _),
    mean_nonnegative hs (hn.integrable one_le_two) hg cg (fun _ => le_max_right _ _),ei,mul_sub]

lemma smear_tail (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hP : Exp.IsGibbs m n β μ P)
    (h : Continuous φ) (hc : HasCompactSupport φ) :
    P[smear φ | tail] =ᵐ[P] fun S => P[N 0 | tail] S * ∫ x, φ x := by
  have := hP.prob
  have hs := gibbsStationary _ _ _ _ hn hm hb _ hP
  have hN := N_lp hn hm hb hP
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq tail_le
    ((smear_lp hs hN h hc).integrable one_le_two)
    (fun _ _ _ => (integrable_condExp.mul_const _).integrableOn) ?_
    (stronglyMeasurable_condExp.mul_const _).aestronglyMeasurable
  intro A ha _
  rw [integral_mul_const, setIntegral_condExp tail_le (hN.integrable one_le_two) ha]
  by_cases hp : P A = 0
  · simp [Measure.restrict_eq_zero.mpr hp]
  have hQ := tail_gibbs hP ha hp
  have key := smear_mean (tail_stationary hn hm hb hP ha hp) (N_lp hn hm hb hQ) h hc
  rw [ProbabilityTheory.cond, integral_smul_measure, integral_smul_measure,
    smul_eq_mul,smul_eq_mul,mul_assoc] at key
  have hne : ((P A)⁻¹).toReal ≠ 0 := by
    rw [ENNReal.toReal_inv]
    exact inv_ne_zero (ENNReal.toReal_ne_zero.mpr ⟨hp,measure_ne_top _ _⟩)
  exact mul_left_cancel₀ hne key.symm

theorem smoothed_limit (hn : 2 < n) (hm : n < m) (hb : 0 < β)
    (hP : Exp.IsGibbs m n β μ P) {ψ : Plane → ℝ}
    (h : Continuous φ) (hc : HasCompactSupport φ) (k : Continuous ψ) (kc : HasCompactSupport ψ) :
    Tendsto (fun y : Plane => ∫ S, (∑' x : S.val, φ x.val) *
      (∑' x : S.val, ψ (x.val - y)) ∂P) far
      (𝓝 ((∫ S, (P[N 0 | tail] S)^2 ∂P) * (∫ x, φ x) * (∫ x, ψ x))) := by
  have hs := gibbsStationary _ _ _ _ hn hm hb _ hP
  have hN := N_lp hn hm hb hP
  have t := mixed_limit hn hm hb hP (smear_lp hs hN h hc) (smear_lp hs hN k kc)
    (smear_meas k) (smear_local kc)
  have e : (∫ S, P[smear φ | tail] S * P[smear ψ | tail] S ∂P) =
      (∫ S, (P[N 0 | tail] S)^2 ∂P) * (∫ x, φ x) * (∫ x, ψ x) := by
    rw [← integral_mul_const, ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [smear_tail hn hm hb hP h hc, smear_tail hn hm hb hP k kc] with S a b
    rw [a,b]
    ring
  rw [e] at t
  refine t.congr fun y => integral_congr_ae (ae_of_all _ fun S => ?_)
  have eq : tr (smear ψ) y S = ∑' x : S.val, ψ (x.val - y) := by
    let E : S.val ≃ (S.shift (-y)).val := Equiv.Set.image _ S.val (add_left_injective (-y))
    rw [tr,smear,← E.tsum_eq]
    rfl
  rw [eq]
  rfl

end Orient
