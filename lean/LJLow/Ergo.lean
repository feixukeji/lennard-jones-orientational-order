import LJLow.StatementCond
import LJLow.GibbsC
import LJLow.GasTr
import Mathlib.Analysis.InnerProductSpace.MeanErgodic

/-!
# Extremal Gibbs states: the density of particles in large squares

A tail event has probability `0` or `1` in an extremal state (`tail01`).  With the mean ergodic theorem of von Neumann it follows that
the number of particles in a large square divided by its area converges to the density in `L¹` (`ergo`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ LJ.Local LJ.LowStatement GB

variable {m n β μ : ℝ} {P : Measure Config}

/-! ### Tail events -/

/-- Events which do not depend on the particles in any bounded set. -/
def TailSet (B : Set Config) : Prop := ∀ (z : Plane) (s : ℝ), 0 < s → ∀ S : Config, S ∈ B ↔ S.out (Local.square z s) ∈ B

lemma cond_gibbs (hP : GibbsState m n β μ P) {B : Set Config} (hB : MeasurableSet B) (hT : TailSet B) (h0 : P B ≠ 0) :
    GibbsState m n β μ ((P B)⁻¹ • P.restrict B) := by
  have := hP.prob
  refine ⟨⟨?_⟩, ?_, fun z s hs f hf => ?_⟩
  · rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)
  · exact Measure.ae_smul_measure (ae_restrict_of_ae hP.tempered) _
  · rw [lintegral_smul_measure, lintegral_smul_measure, ← lintegral_indicator hB, ← lintegral_indicator hB, hP.dlr z s hs _ (hf.indicator hB)]
    congr 1
    refine lintegral_congr fun S => ?_
    set Λ := Local.square z s with hΛ
    have hmem : ∀ N (x : Fin N → Plane), (∀ i, x i ∈ Λ) → ((S.out Λ).add x ∈ B ↔ S ∈ B) := fun N x hx => by
      rw [hT z s hs ((S.out Λ).add x), Config.out_add hx, ← hT z s hs S]
    have hm := measurableSet_square z s
    by_cases hS : S ∈ B
    · rw [indicator_of_mem hS]
      congr 1
      refine le_antisymm (poissonInt_mono_ae hm fun N => Eventually.of_forall fun x hx => ?_) (poissonInt_mono_ae hm fun N => Eventually.of_forall fun x hx => ?_)
      · rw [indicator_of_mem ((hmem N x hx).mpr hS)]
      · rw [indicator_of_mem ((hmem N x hx).mpr hS)]
    · rw [indicator_of_notMem hS]
      have h1 : poissonInt Λ (fun _ x => LowStatement.boltz m n β μ (S.out Λ) x * B.indicator f ((S.out Λ).add x)) ≤ poissonInt Λ fun _ _ => 0 * 0 :=
        poissonInt_mono_ae hm fun N => Eventually.of_forall fun x hx => by
          rw [indicator_of_notMem (fun hc => hS ((hmem N x hx).mp hc)), mul_zero]; exact zero_le
      rw [poissonInt_const_mul ENNReal.zero_ne_top, zero_mul] at h1
      rw [le_antisymm h1 zero_le, mul_zero]

/-- **Zero-one law** for extremal states. -/
theorem tail01 (hP : ExtremalGibbs m n β μ P) {B : Set Config} (hB : MeasurableSet B) (hT : TailSet B) : P B = 0 ∨ P Bᶜ = 0 := by
  have := hP.1.prob
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have hT' : TailSet Bᶜ := fun z s hs S => not_congr (hT z s hs S)
  obtain ⟨t, ht⟩ : ∃ t, t = (P B).toReal := ⟨_, rfl⟩
  have h3 : P Bᶜ = 1 - P B := prob_compl_eq_one_sub hB
  have ht0 : 0 < t := by rw [ht]; exact ENNReal.toReal_pos h1 (measure_ne_top _ _)
  have e1 : ENNReal.ofReal t = P B := by rw [ht]; exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have e2 : ENNReal.ofReal (1 - t) = P Bᶜ := by rw [h3, ENNReal.ofReal_sub _ ht0.le, ENNReal.ofReal_one, e1]
  have ht1 : t < 1 := by
    by_contra hc
    rw [← e2, ENNReal.ofReal_of_nonpos (by linarith)] at h2
    exact h2 rfl
  obtain ⟨h5, -⟩ := hP.2 _ _ t (cond_gibbs hP.1 hB hT h1) (cond_gibbs hP.1 hB.compl hT' h2) ht0 ht1 (by
    rw [e1, e2, smul_smul, smul_smul, ENNReal.mul_inv_cancel h1 (measure_ne_top _ _), ENNReal.mul_inv_cancel h2 (measure_ne_top _ _), one_smul, one_smul,
      Measure.restrict_add_restrict_compl hB])
  have h6 := congrArg (fun Q : Measure Config => Q Bᶜ) h5
  simp only [Measure.smul_apply, Measure.restrict_apply hB.compl, compl_inter_self, measure_empty, smul_zero] at h6
  exact h2 h6.symm

/-! ### The mean ergodic theorem for two operators -/

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma birk_sub (U : E →L[ℝ] E) (hU : ‖U‖ ≤ 1) (k : ℕ) (a b : E) : ‖birkhoffAverage ℝ U id k a - birkhoffAverage ℝ U id k b‖ ≤ ‖a - b‖ := by
  have hi : ∀ i (z : E), ‖U^[i] z‖ ≤ ‖z‖ := fun i z => by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ((U.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hU)).trans ih
  have hs : ∀ i, U^[i] a - U^[i] b = U^[i] (a - b) := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_sub]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [birkhoffAverage]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold birkhoffAverage birkhoffSum
  simp only [id]
  rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_inv, Real.norm_natCast, inv_mul_le_iff₀ hk0]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (by rw [hs]; exact hi i _ : ‖U^[i] a - U^[i] b‖ ≤ ‖a - b‖)).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma two_ergodic [CompleteSpace E] (U V : E →L[ℝ] E) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (x : E) :
    ∃ y, Tendsto (fun k : ℕ => birkhoffAverage ℝ U id k (birkhoffAverage ℝ V id k x)) atTop (𝓝 y) := by
  have h1 := V.tendsto_birkhoffAverage_orthogonalProjection hV x
  obtain ⟨v, hv⟩ : ∃ v : E, Tendsto (fun k : ℕ => birkhoffAverage ℝ V id k x) atTop (𝓝 v) := ⟨_, h1⟩
  obtain ⟨y, hy⟩ : ∃ y : E, Tendsto (fun k : ℕ => birkhoffAverage ℝ U id k v) atTop (𝓝 y) := ⟨_, U.tendsto_birkhoffAverage_orthogonalProjection hU v⟩
  refine ⟨y, ?_⟩
  have h2 : Tendsto (fun k : ℕ => birkhoffAverage ℝ U id k (birkhoffAverage ℝ V id k x) - birkhoffAverage ℝ U id k v) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => birk_sub U hU k _ _) ?_
    have := (hv.sub_const v).norm
    rwa [sub_self, norm_zero] at this
  have h3 := h2.add hy
  simpa using h3

end

/-! ### Shifts and numbers of particles -/

/-- The number of particles in the squares of `B`. -/
noncomputable def Nr (B : Finset Site) (S : Config) : ℝ≥0∞ := S.meas (region (B : Set Site))

lemma measurable_Nr (B : Finset Site) : Measurable (Nr B) := Config.measurable_meas_set measurable_id (measurable_snd (measurableSet_region _))

lemma region_ball (B : Finset Site) : ∃ r : ℝ, region (B : Set Site) ⊆ Metric.closedBall 0 r := by
  obtain ⟨R, hR⟩ := (B.finite_toSet.image fun q => ‖dgv q‖).bddAbove
  refine ⟨R + 2, fun z hz => ?_⟩
  rw [mem_region, Finset.mem_coe] at hz
  have h1 : ‖dgv (sqIx z)‖ ≤ R := hR (mem_image_of_mem _ (Finset.mem_coe.mpr hz))
  have h2 : ‖z - dgv (sqIx z)‖ ≤ 2 * 1 := by
    refine norm_le_of_coord fun i => ?_
    obtain ⟨a, b, c, d⟩ := sqIx_le z
    fin_cases i
    · simp only [dgv, Fin.zero_eta, PiLp.sub_apply]; rw [abs_le]; constructor <;> simp <;> linarith
    · simp only [dgv, Fin.mk_one, PiLp.sub_apply]; rw [abs_le]; constructor <;> simp <;> linarith
  rw [mem_closedBall_zero_iff]
  have := norm_le_norm_add_norm_sub' z (dgv (sqIx z))
  linarith

lemma Nr_ne_top (B : Finset Site) (S : Config) : Nr B S ≠ ⊤ := by
  obtain ⟨r, hr⟩ := region_ball B
  exact (S.meas_lt_top_of_bdd hr).ne

lemma Nr_shift (B : Finset Site) (S : Config) (v : Site) : Nr (tr v B) (S.shift (dgv v)) = Nr B S := by
  have h := S.meas_shift (dgv v) ((region ((tr v B : Finset Site) : Set Site)).indicator 1)
  have e : (fun x => (region ((tr v B : Finset Site) : Set Site)).indicator (1 : Plane → ℝ≥0∞) (x + dgv v)) = (region (B : Set Site)).indicator 1 := by
    rw [← region_tr v B]; rfl
  rw [e, lintegral_indicator_one (measurableSet_region _), lintegral_indicator_one (measurableSet_region _)] at h
  exact h

lemma Nr_union (B : Finset Site) (S : Config) : Nr B S = ∑ q ∈ B, Nr {q} S := by
  classical
  unfold Nr
  have e : region (B : Set Site) = ⋃ q ∈ B, region (({q} : Finset Site) : Set Site) := by
    ext z; simp [mem_region]
  rw [e, measure_biUnion_finset _ fun q _ => measurableSet_region _]
  intro q _ q' _ hne
  refine Set.disjoint_left.mpr fun z hz hz' => hne ?_
  simp only [mem_region, Finset.coe_singleton, mem_singleton_iff] at hz hz'
  exact hz.symm.trans hz'

lemma tr_box (v : Site) : tr v ({0} : Finset Site) = {v} := by
  ext z; rw [mem_tr]; simp [sub_eq_zero]

lemma region_zero : region ((({0} : Finset Site)) : Set Site) = Local.square 0 1 := by
  ext z
  rw [mem_region, Finset.coe_singleton, mem_singleton_iff, ← mem_unitSq]
  constructor
  · intro h i
    have e : (0 : Plane) i = 0 := rfl
    rw [e, zero_add]
    obtain ⟨⟨a, b⟩, c, d⟩ := h
    fin_cases i
    · exact ⟨by simpa using a, by simpa using b⟩
    · exact ⟨by simpa using c, by simpa using d⟩
  · intro h
    have h0 := h 0
    have h1 := h 1
    have e0 : (0 : Plane) 0 = 0 := rfl
    have e1 : (0 : Plane) 1 = 0 := rfl
    rw [e0, zero_add] at h0
    rw [e1, zero_add] at h1
    exact ⟨by simpa using h0, by simpa using h1⟩

/-- The law of the number of particles does not depend on the position of the square. -/
lemma lintegral_Nr (hP : Stationary P) {F : ℝ≥0∞ → ℝ≥0∞} (hF : Measurable F) (B : Finset Site) (v : Site) :
    ∫⁻ S, F (Nr (tr v B) S) ∂P = ∫⁻ S, F (Nr B S) ∂P := by
  have h := lintegral_shift hP (hF.comp (measurable_Nr (tr v B))) (dgv v)
  simp only [Function.comp, Nr_shift] at h
  exact h.symm

lemma mean_Nr (hP : Stationary P) (B : Finset Site) : ∫⁻ S, Nr B S ∂P = B.card * density P := by
  have h1 : ∀ q : Site, ∫⁻ S, Nr {q} S ∂P = density P := fun q => by
    have h := lintegral_Nr hP (F := fun x => x) measurable_id {0} q
    rw [tr_box] at h
    rw [h]
    unfold density Nr; rw [region_zero]
  simp_rw [Nr_union B]
  rw [lintegral_finsetSum _ fun q _ => measurable_Nr _, Finset.sum_congr rfl fun q _ => h1 q, Finset.sum_const, nsmul_eq_mul]

/-- The second moment of the number of particles in a unit square. -/
lemma second_Nr (hn : 2 < n) (hm : n < m) (hG : GibbsState m n β μ P) (hP : Stationary P) (hβ : 0 < β) (q : Site) : ∫⁻ S, Nr {q} S ^ 2 ∂P ≠ ⊤ := by
  have h0 := lintegral_Nr hP (F := fun x => x ^ 2) (measurable_id.pow_const 2) {0} q
  rw [tr_box] at h0
  rw [h0]
  obtain ⟨s, hs, hs1, hM⟩ := second_moment hn hm hG hP hβ
  set I := (Finset.Icc (0 : ℤ) ⌊1 / s⌋ ×ˢ Finset.Icc (0 : ℤ) ⌊1 / s⌋ : Finset (ℤ × ℤ)) with hI
  have h1 : ∀ S : Config, Nr {0} S ^ 2 ≤ (I.card : ℝ≥0∞) * ∑ r ∈ I, gridN s S r ^ 2 := fun S => by
    have h2 : Nr {0} S ≤ ∑ r ∈ I, gridN s S r := by
      unfold Nr; rw [region_zero]
      refine (measure_mono (unit_square_cover hs)).trans ((measure_iUnion_le _).trans ?_)
      rw [tsum_fintype, ← Finset.sum_coe_sort I]; rfl
    refine (pow_le_pow_left₀ zero_le h2 2).trans ?_
    have h3 := ENNReal.inner_le_Lp_mul_Lq I (fun _ => 1) (fun r => gridN s S r) Real.HolderConjugate.two_two
    simp only [one_mul, ENNReal.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one, ENNReal.rpow_two] at h3
    refine (pow_le_pow_left₀ zero_le h3 2).trans (le_of_eq ?_)
    have key : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    rw [mul_pow, key, key, one_pow, mul_one]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono h1)
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun r _ => (measurable_gridN s r).pow_const 2), lintegral_finsetSum _ fun r _ => (measurable_gridN s r).pow_const 2]
  simp_rw [lintegral_gridN_sq hP]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.sum_ne_top.mpr fun _ _ => hM)

/-! ### The ergodic theorem -/

/-- The number of particles in `[0, k)²` divided by the area. -/
noncomputable def av (k : ℕ) (S : Config) : ℝ := ((k : ℝ) ^ 2)⁻¹ * (Nr (box0 k) S).toReal

lemma measurable_av (k : ℕ) : Measurable (av k) := (measurable_Nr _).ennreal_toReal.const_mul _

lemma av_nonneg (k : ℕ) (S : Config) : 0 ≤ av k S := by unfold av; positivity

lemma av_out (k : ℕ) (S : Config) {Λ : Set Plane} (hΛ : MeasurableSet Λ) :
    av k (S.out Λ) ≤ av k S ∧ av k S ≤ av k (S.out Λ) + ((k : ℝ) ^ 2)⁻¹ * (S.meas (region (box0 k : Set Site) ∩ Λ)).toReal := by
  have hf := Nr_ne_top (box0 k) S
  have h1 : Nr (box0 k) S = Nr (box0 k) (S.out Λ) + S.meas (region (box0 k : Set Site) ∩ Λ) := by
    unfold Nr
    rw [S.meas_out hΛ, Measure.restrict_apply (measurableSet_region _), ← Set.sdiff_eq, add_comm]
    exact (measure_inter_add_sdiff _ hΛ).symm
  have h2 : Nr (box0 k) (S.out Λ) ≠ ⊤ := Nr_ne_top _ _
  have h3 : S.meas (region (box0 k : Set Site) ∩ Λ) ≠ ⊤ := ne_top_of_le_ne_top hf (measure_mono inter_subset_left)
  have h4 : (Nr (box0 k) S).toReal = (Nr (box0 k) (S.out Λ)).toReal + (S.meas (region (box0 k : Set Site) ∩ Λ)).toReal := by
    rw [h1, ENNReal.toReal_add h2 h3]
  have h5 : 0 ≤ ((k : ℝ) ^ 2)⁻¹ := by positivity
  unfold av
  rw [h4, mul_add]
  exact ⟨le_add_of_nonneg_right (mul_nonneg h5 ENNReal.toReal_nonneg), le_rfl⟩

/-- The upper limit of the densities along a sequence of boxes does not depend on the particles in a bounded set. -/
lemma limsup_out {ns : ℕ → ℕ} (hns : StrictMono ns) (S : Config) (z : Plane) (s : ℝ) :
    limsup (fun i => ENNReal.ofReal (av (ns i) (S.out (Local.square z s)))) atTop = limsup (fun i => ENNReal.ofReal (av (ns i) S)) atTop := by
  set Λ := Local.square z s with hΛ
  have hm : MeasurableSet Λ := measurableSet_square z s
  have hfin : S.meas Λ ≠ ⊤ := by
    refine (S.meas_lt_top_of_bdd (r := ‖z‖ + 2 * s) fun x hx => ?_).ne
    have h := square_subset_ball _ _ hx
    rw [mem_closedBall_iff_norm] at h
    rw [mem_closedBall_zero_iff]
    have := norm_le_norm_add_norm_sub' x z
    linarith
  have hlim : Tendsto (fun i => ENNReal.ofReal ((((ns i : ℕ) : ℝ) ^ 2)⁻¹ * (S.meas Λ).toReal)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i => ((ns i : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hns.tendsto_atTop
    have h2 : Tendsto (fun i => (((ns i : ℕ) : ℝ) ^ 2)⁻¹ * (S.meas Λ).toReal) atTop (𝓝 (0 * (S.meas Λ).toReal)) :=
      ((tendsto_pow_atTop two_ne_zero).comp h1).inv_tendsto_atTop.mul_const _
    rw [zero_mul] at h2
    have h3 := (ENNReal.continuous_ofReal.tendsto 0).comp h2
    rwa [ENNReal.ofReal_zero] at h3
  refine le_antisymm (limsup_le_limsup (Eventually.of_forall fun i => ENNReal.ofReal_le_ofReal (av_out _ S hm).1)) ?_
  rw [← ENNReal.limsup_add_of_right_tendsto_zero hlim (fun i => ENNReal.ofReal (av (ns i) (S.out Λ)))]
  refine limsup_le_limsup (Eventually.of_forall fun i => ?_)
  simp only [Pi.add_apply]
  rw [← ENNReal.ofReal_add (av_nonneg _ _) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((av_out _ S hm).2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))))
  exact ENNReal.toReal_mono hfin (measure_mono inter_subset_right)

lemma int_abs_le [IsProbabilityMeasure P] (f : Lp ℝ 2 P) : ∫ S, |f S| ∂P ≤ ‖f‖ := by
  have h1 : ∫ S, |f S| ∂P = (eLpNorm f 1 P).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable f), ← integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f)]; rfl
  rw [h1, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

lemma tr_single (v q : Site) : tr v ({q} : Finset Site) = {q + v} := by
  ext z; rw [mem_tr]; simp [sub_eq_iff_eq_add]

/-- The densities in the boxes converge in `L²`. -/
lemma ergo_lim (hprob : IsProbabilityMeasure P) (hP : Stationary P) (h2 : ∀ q, ∫⁻ S, Nr {q} S ^ 2 ∂P ≠ ⊤) :
    ∃ (y : Lp ℝ 2 P) (A : ℕ → Lp ℝ 2 P), (∀ k, A k =ᵐ[P] av k) ∧ Tendsto A atTop (𝓝 y) := by
  have hT : ∀ q : Site, MemLp (fun S : Config => (Nr {q} S).toReal) 2 P := fun q => by
    refine (memLp_two_iff_integrable_sq (measurable_Nr _).ennreal_toReal.aestronglyMeasurable).mpr ?_
    have := integrable_toReal_of_lintegral_ne_top ((measurable_Nr {q}).pow_const 2).aemeasurable (h2 q)
    exact this.congr (Eventually.of_forall fun S => by simp only [ENNReal.toReal_pow])
  set t : Site → Lp ℝ 2 P := fun q => (hT q).toLp _ with ht
  have mp : ∀ w : Plane, MeasurePreserving (Config.shift w) P P := fun w => ⟨Config.measurable_shift' w, hP.shift w⟩
  set W : Site → Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P := fun v => (Lp.compMeasurePreservingₗᵢ ℝ (Config.shift (dgv (-v))) (mp _)).toContinuousLinearMap with hW
  have hWn : ∀ v, ‖W v‖ ≤ 1 := fun v => LinearIsometry.norm_toContinuousLinearMap_le _
  have hWt : ∀ v q, W v (t q) = t (q + v) := fun v q => by
    change Lp.compMeasurePreserving (Config.shift (dgv (-v))) (mp _) ((hT q).toLp _) = _
    rw [Lp.toLp_compMeasurePreserving (hT q) (mp _)]
    refine (MemLp.toLp_eq_toLp_iff _ _).mpr (Eventually.of_forall fun S => ?_)
    have h3 := Nr_shift {q + v} S (-v)
    rw [tr_single, add_neg_cancel_right] at h3
    simp only [Function.comp, h3]
  have hit : ∀ v q (i : ℕ), (W v)^[i] (t q) = t (q + i • v) := fun v q i => by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply', ih, hWt, add_assoc, succ_nsmul]
  have hlin : ∀ v (i : ℕ) (c : ℝ) (s : Finset ℕ) (g : ℕ → Lp ℝ 2 P), (W v)^[i] (c • ∑ j ∈ s, g j) = c • ∑ j ∈ s, (W v)^[i] (g j) := fun v i c s g => by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Function.iterate_succ_apply', ih, map_smul, map_sum]
  obtain ⟨y, hy⟩ := two_ergodic (W (1, 0)) (W (0, 1)) (hWn _) (hWn _) (t 0)
  refine ⟨y, _, fun k => ?_, hy⟩
  have e1 : birkhoffAverage ℝ (W (1, 0)) id k (birkhoffAverage ℝ (W (0, 1)) id k (t 0)) =
      (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, t ((i : ℤ), (j : ℤ)) := by
    unfold birkhoffAverage birkhoffSum
    simp only [id, hlin, hit]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ext <;> simp
  rw [e1]
  have a1 : ∀ᵐ S ∂P, ∀ q : Site, t q S = (Nr {q} S).toReal := ae_all_iff.mpr fun q => (hT q).coeFn_toLp
  have a2 : ∀ᵐ S ∂P, ∀ i : ℕ, ((k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, t ((i : ℤ), (j : ℤ)) : Lp ℝ 2 P) S = (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, t ((i : ℤ), (j : ℤ)) S :=
    ae_all_iff.mpr fun i => by
      filter_upwards [Lp.coeFn_smul (k : ℝ)⁻¹ (∑ j ∈ Finset.range k, t ((i : ℤ), (j : ℤ))), Lp.coeFn_finsetSum (Finset.range k) fun j => t ((i : ℤ), (j : ℤ))] with S g1 g2
      rw [g1, Pi.smul_apply, g2, Finset.sum_apply, smul_eq_mul]
  filter_upwards [a1, a2, Lp.coeFn_smul (k : ℝ)⁻¹ (∑ i ∈ Finset.range k, (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, t ((i : ℤ), (j : ℤ))),
    Lp.coeFn_finsetSum (Finset.range k) fun i => (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, t ((i : ℤ), (j : ℤ))] with S b1 b2 b3 b4
  rw [b3, Pi.smul_apply, b4, Finset.sum_apply, smul_eq_mul]
  simp only [b2, b1]
  unfold av
  rw [Nr_union, ENNReal.toReal_sum fun q _ => Nr_ne_top _ _, ← Finset.mul_sum, ← mul_assoc, ← mul_inv, ← pow_two]
  congr 1
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun q => ((q.1 : ℤ), (q.2 : ℤ))) (fun q => (q.1.toNat, q.2.toNat)) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_product, Finset.mem_range] at hq
    rw [mem_boxK]; simp only; omega
  · intro q hq
    rw [mem_boxK] at hq
    simp only [Finset.mem_product, Finset.mem_range]; omega
  · intro q _; simp
  · intro q hq
    rw [mem_boxK] at hq
    ext <;> simp <;> omega
  · intro q _; rfl

/-- **The density of an extremal state is not random.** -/
theorem ergo (hn : 2 < n) (hm : n < m) (hE : ExtremalGibbs m n β μ P) (hP : Stationary P) (hβ : 0 < β) :
    (∀ k, Integrable (av k) P) ∧ Tendsto (fun k => ∫ S, |av k S - (density P).toReal| ∂P) atTop (𝓝 0) := by
  have hprob := hE.1.prob
  have hd := density_ne_top hn hm hE.1 hP hβ
  obtain ⟨y, A, hA, hy⟩ := ergo_lim hprob hP (second_Nr hn hm hE.1 hP hβ)
  have hAi : ∀ f : Lp ℝ 2 P, Integrable f P := fun f => (Lp.memLp f).integrable one_le_two
  have hai : ∀ k, Integrable (av k) P := fun k => (hAi (A k)).congr (hA k)
  refine ⟨hai, ?_⟩
  -- the limit is constant
  have hmeas : TendstoInMeasure P (fun k => av k) atTop y := (tendstoInMeasure_of_tendsto_Lp hy).congr hA EventuallyEq.rfl
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  set h : Config → ℝ≥0∞ := fun S => limsup (fun i => ENNReal.ofReal (av (ns i) S)) atTop with hh
  have hhm : Measurable h := Measurable.limsup fun i => (measurable_av _).ennreal_ofReal
  have hhy : ∀ᵐ S ∂P, h S = ENNReal.ofReal (y S) ∧ 0 ≤ y S := by
    filter_upwards [hae] with S hS
    exact ⟨((ENNReal.continuous_ofReal.tendsto _).comp hS).limsup_eq, ge_of_tendsto' hS fun i => av_nonneg _ _⟩
  obtain ⟨c, hc⟩ : ∃ c, h =ᵐ[P] Function.const Config c := by
    refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
    have hT : TailSet (h ⁻¹' U) := fun z s _ S => by
      rw [mem_preimage, mem_preimage, hh]
      simp only [limsup_out hns S z s]
    rcases tail01 hE (hhm hU) hT with h0 | h0
    · right; exact measure_eq_zero_iff_ae_notMem.mp h0
    · left
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with S hS
      by_contra hc
      exact hS hc
  obtain ⟨r, hr⟩ : ∃ r, r = c.toReal := ⟨_, rfl⟩
  have hyr : ∀ᵐ S ∂P, y S = r := by
    filter_upwards [hhy, hc] with S h1 h2
    rw [hr, ← show h S = c from h2, h1.1, ENNReal.toReal_ofReal h1.2]
  -- convergence in the mean
  have hL : Tendsto (fun k => ∫ S, |av k S - r| ∂P) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => ‖A k - y‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hy
    refine squeeze_zero (fun k => integral_nonneg fun S => abs_nonneg _) (fun k => ?_) h1
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (int_abs_le (A k - y))
    filter_upwards [hA k, hyr, Lp.coeFn_sub (A k) y] with S g1 g2 g3
    rw [g3, Pi.sub_apply, g1, g2]
  have hmean : ∀ k : ℕ, 1 ≤ k → ∫ S, av k S ∂P = (density P).toReal := fun k hk => by
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    unfold av
    rw [integral_const_mul, integral_toReal (measurable_Nr _).aemeasurable (Eventually.of_forall fun S => (Nr_ne_top _ S).lt_top), mean_Nr hP, card_box0,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ← mul_assoc]
    push_cast
    rw [inv_mul_cancel₀ (pow_ne_zero 2 hk0), one_mul]
  have hrρ : (density P).toReal = r := by
    have h1 : ∀ᶠ k : ℕ in atTop, |(density P).toReal - r| ≤ ∫ S, |av k S - r| ∂P := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have h2 := abs_integral_le_integral_abs (f := fun S => av k S - r) (μ := P)
      rwa [integral_sub (hai k) (integrable_const _), hmean k hk, integral_const, probReal_univ, one_smul] at h2
    have h2 := ge_of_tendsto hL h1
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h2)
  rw [hrρ]; exact hL

end LJ.Low
