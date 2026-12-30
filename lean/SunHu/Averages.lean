import SunHu.Correlation

/-! The passage from §9.2, (9.3), to the two tail means.
Spatial averages use the disjoint half-open unit squares in Dₖ. -/
open LJ LJ.Local MeasureTheory Set Filter Topology Finset
open scoped InnerProductSpace
noncomputable section
namespace SunHu

def grid (i j : ℕ) : Plane := !₂[(i:ℝ),(j:ℝ)]
def average {E : Type*} [AddCommMonoid E] [SMul ℝ E] (F : Plane → E) (k : ℕ) :=
  (k:ℝ)⁻¹ • ∑ i ∈ Finset.range k, (k:ℝ)⁻¹ • ∑ j ∈ Finset.range k, F (grid i j)

def fieldAvg (f : Config → ℂ) (k : ℕ) (S : Config) :=
  average (fun y => obs f y S) k

theorem grid_norm (i j : ℕ) : (i:ℝ) ≤ ‖grid i j‖ := by
  simpa [grid] using abs_coord_le (grid i j) 0

theorem row_limit (F : Plane → ℝ) {z A : ℝ} (bd : ∀ y, |F y| ≤ A)
    (h : Tendsto F (Bornology.cobounded Plane) (𝓝 z)) :
    Tendsto (fun i : ℕ => ⨆ j, |F (grid i j)-z|) atTop (𝓝 0) := by
  have b (i : ℕ) : BddAbove (Set.range (fun j => |F (grid i j)-z|)) :=
    ⟨A+|z|, by rintro _ ⟨j,rfl⟩; exact (abs_sub _ _).trans (add_le_add_left (bd _) _)⟩
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  have e : Bornology.IsBounded {y | dist (F y) z < ε/2}ᶜ :=
    Bornology.isBounded_compl_iff.mpr (Metric.tendsto_nhds.mp h _ (half_pos he))
  obtain ⟨r,hr⟩ := e.subset_closedBall 0
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop r)] with i hi
  have l := le_ciSup (f:=fun j => |F (grid i j)-z|) (b i) 0
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ((abs_nonneg _).trans l)]
  apply lt_of_le_of_lt _ (half_lt_self he)
  refine ciSup_le (fun j => ?_)
  rw [←Real.dist_eq]
  by_contra! hj
  exact (not_le_of_gt (hi.trans_le (grid_norm i j)))
    (mem_closedBall_zero_iff.mp (hr (not_lt.mpr hj.le)))

theorem average_limit (F : Plane → ℝ) {z A : ℝ} (bd : ∀ y, |F y| ≤ A)
    (h : Tendsto F (Bornology.cobounded Plane) (𝓝 z)) : Tendsto (average F) atTop (𝓝 z) := by
  let R (i : ℕ) := ⨆ j, |F (grid i j)-z|
  have b (i j : ℕ) : |F (grid i j)-z| ≤ R i := by
    refine le_ciSup (f:=fun j => |F (grid i j)-z|) ?_ j
    exact ⟨A+|z|, by rintro _ ⟨l,rfl⟩; exact (abs_sub _ _).trans (add_le_add_left (bd _) _)⟩
  let t := fun k : ℕ => (k:ℝ)⁻¹ * ∑ i ∈ Finset.range k, R i
  have ht : Tendsto t atTop (𝓝 0) := (row_limit F bd h).cesaro
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  filter_upwards [ht.eventually (gt_mem_nhds he),eventually_gt_atTop 0] with k hk pos
  have kp : (k:ℝ) ≠ 0 := by positivity
  have av (w : ℝ) : (k:ℝ)⁻¹ * (∑ _j ∈ Finset.range k, w) = w := by
    rw [sum_const,card_range,nsmul_eq_mul,inv_mul_cancel_left₀ kp]
  have a : average F k - z = (k:ℝ)⁻¹ * ∑ i ∈ Finset.range k,
      (k:ℝ)⁻¹ * ∑ j ∈ Finset.range k, (F (grid i j) - z) := by
    simp only [average, smul_eq_mul,sum_sub_distrib,mul_sub,av]
  rw [Real.dist_eq,a,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)⁻¹)]
  apply lt_of_le_of_lt _ hk
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)⁻¹)]
  exact (mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _ => b i j)))
    (by positivity : 0 ≤ (k:ℝ)⁻¹)).trans (av _).le

variable {P : Measure Config} {f : Config → ℂ}

def U (ts : TailStationary P) (x : Plane) : Space P →L[ℝ] Space P :=
  (Lp.compMeasurePreservingₗᵢ ℝ (Config.shift (-x)) (ts.mp _)).toContinuousLinearMap

theorem U_translate (ts : TailStationary P) (x y : Plane) (hf : MemLp f 2 P) :
    U ts x (tr ts y (lift hf)) = tr ts (x+y) (lift hf) := by
  change Lp.compMeasurePreserving _ (ts.mp (-x)) _ = _
  unfold tr lift
  rw [Lp.toLp_compMeasurePreserving, Lp.toLp_compMeasurePreserving,Lp.toLp_compMeasurePreserving]
  refine (MemLp.toLp_eq_toLp_iff _ _).mpr (ae_of_all _ (fun S => ?_))
  simp only [Function.comp_apply,Config.shift_shift,neg_add]

theorem avg_exists (ts : TailStationary P) (hf : MemLp f 2 P) :
    ∃ w, Tendsto (average fun y => tr ts y (lift hf)) atTop (𝓝 w) := by
  let v : Plane → Space P := fun y => tr ts y (lift hf)
  have u (x) : ‖U ts x‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  have it (x y : Plane) (i : ℕ) : (U ts x)^[i] (v y) = v (i • x + y) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih]
      unfold v
      rw [U_translate,succ_nsmul]
      rw [show x + (i • x + y) = i • x + x + y by abel]
  have lin (x : Plane) (i : ℕ) (c : ℝ) (s : Finset ℕ) (a : ℕ → Space P) :
      (U ts x)^[i] (c • ∑ j ∈ s, a j) = c • ∑ j ∈ s, (U ts x)^[i] (a j) := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Function.iterate_succ_apply', ih, map_smul, map_sum]
  obtain ⟨w,hw⟩ := Low.two_ergodic _ _ (u (grid 1 0)) (u (grid 0 1)) (v 0)
  refine ⟨w,hw.congr (fun k => ?_)⟩
  unfold birkhoffAverage birkhoffSum
  change _ = average v k
  simp only [id,lin,it,average]
  congr 1
  apply sum_congr rfl
  intro i _
  congr 1
  apply sum_congr rfl
  intro j _
  congr 1
  ext p
  fin_cases p <;> simp [grid]


theorem realL2 (a b : Space P) : ⟪a,b⟫_ℝ = (⟪a,b⟫_ℂ).re := by
  rw [L2.inner_def,L2.inner_def,←RCLike.re_to_complex,←integral_re (L2.integrable_inner a b)]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => real_inner_eq_re_inner ℂ _ _

/-- Identify the mean-ergodic limit with the exterior projection.
This avoids choosing representatives of conditional laws. -/
theorem average_l2 [IsFiniteMeasure P] (ts : TailStationary P) (hf : MemLp f 2 P)
    (loc : LocalTest f) :
    Tendsto (average fun y => tr ts y (lift hf)) atTop (𝓝 (center (lift hf))) := by
  obtain ⟨v,hv⟩ := avg_exists ts hf
  have a (w : Space P) : ⟪v,w⟫_ℝ = ⟪center (lift hf),w⟫_ℝ := by
    let F := fun y => ⟪tr ts y (lift hf),w⟫_ℝ
    have b (y) : |F y| ≤ ‖lift hf‖*‖w‖ := by
      apply (abs_real_inner_le_norm _ _).trans
      rw [tr,Lp.norm_compMeasurePreserving]
    have c : Tendsto F (Bornology.cobounded Plane) (𝓝 ⟪center (lift hf),w⟫_ℝ) := by
      simp only [F,realL2]
      exact Complex.continuous_re.continuousAt.tendsto.comp (weak_limit ts hf loc w)
    have d := hv.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=w))
    apply tendsto_nhds_unique d
    have H := average_limit F b c
    unfold average at H ⊢
    simp only [real_inner_smul_left,sum_inner]
    exact H
  have j := a (v-center (lift hf))
  rw [←sub_eq_zero,←inner_sub_left,inner_self_eq_zero,sub_eq_zero] at j
  rwa [←j]

theorem field_rep (ts : TailStationary P) (hf : MemLp f 2 P) (k : ℕ) :
    ⇑(average (fun y => tr ts y (lift hf)) k) =ᵐ[P] fieldAvg f k := by
  let V := fun i j => tr ts (grid i j) (lift hf)
  let A := fun i => (k:ℝ)⁻¹ • ∑ j ∈ Finset.range k, V i j
  have a (i) : ⇑(A i) =ᵐ[P] (fun S =>
      (k:ℝ)⁻¹ • ∑ j ∈ Finset.range k, obs f (grid i j) S) := by
    have h := ae_all_iff.mpr (fun j : ℕ => tr_ae ts hf (grid i j))
    filter_upwards [Lp.coeFn_smul (k:ℝ)⁻¹ (∑ j ∈ Finset.range k, V i j),
      Lp.coeFn_finsetSum (Finset.range k) (V i),h] with S h1 h2 h3
    unfold A
    rw [h1,Pi.smul_apply,h2,Finset.sum_apply]
    simp only [V,h3]
  filter_upwards [Lp.coeFn_smul (k:ℝ)⁻¹ (∑ i ∈ Finset.range k, A i),
    Lp.coeFn_finsetSum (Finset.range k) A,ae_all_iff.mpr a] with S h1 h2 h3
  change ((k:ℝ)⁻¹ • ∑ i ∈ Finset.range k, A i : Space P) S = _
  rw [h1,Pi.smul_apply,h2,Finset.sum_apply]
  simp only [h3,fieldAvg,average]

theorem l1_bound [IsProbabilityMeasure P] (w : Space P) : (∫ S, ‖w S‖ ∂P) ≤ ‖w‖ := by
  rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable w),
      ←eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable w),Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top w) (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

theorem l1_norm_limit [IsProbabilityMeasure P] {u : ℕ → Space P} {w : Space P}
    (conv : Tendsto u atTop (𝓝 w)) :
    Tendsto (fun k => ∫ S, ‖u k S‖ ∂P) atTop (𝓝 (∫ S, ‖w S‖ ∂P)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp conv ε he] with k hk
  rw [dist_eq_norm,←integral_sub ((Lp.memLp _).integrable (by norm_num)).norm
    ((Lp.memLp _).integrable (by norm_num)).norm]
  rw [dist_eq_norm] at hk
  apply lt_of_le_of_lt _ hk
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans _ (l1_bound (u k-w))
  refine integral_mono_ae ?_ ((Lp.memLp _).integrable (by norm_num)).norm ?_
  · exact (((Lp.memLp _).integrable (by norm_num)).norm.sub
      ((Lp.memLp _).integrable (by norm_num)).norm).norm
  · filter_upwards [Lp.coeFn_sub (u k) w] with S hs
    simp only [hs,Pi.sub_apply]
    rw [Real.norm_eq_abs]
    exact abs_norm_sub_norm_le _ _

theorem norm_of_avg [IsProbabilityMeasure P] (ts : TailStationary P) (hf : MemLp f 2 P)
    (loc : LocalTest f) :
    Tendsto (fun k => ∫ S, ‖fieldAvg f k S‖ ∂P) atTop (𝓝 (∫ S, ‖P[f | tail] S‖ ∂P)) := by
  have a := l1_norm_limit (average_l2 ts hf loc)
  rw [show (∫ S, ‖P[f | tail] S‖ ∂P) = ∫ S, ‖center (lift hf) S‖ ∂P from
    integral_congr_ae (by filter_upwards [center_ae hf] with S h; rw [h])]
  apply a.congr
  intro k
  apply integral_congr_ae
  filter_upwards [field_rep ts hf k] with S h
  rw [h]

end SunHu

