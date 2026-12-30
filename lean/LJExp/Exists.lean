import LJExp.Trunc
import LJExp.Trans

/-!
# Gibbs states exist

A limit of the free distributions in the squares `box L` satisfies the DLR equations in all squares.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Exp

open LJ LJ.Local

variable {m n β μ : ℝ}

lemma exists_boxR (r : ℤ × ℤ) : ∃ j : ℕ, r ∈ boxR j := by
  refine ⟨r.1.natAbs + r.2.natAbs, ?_⟩
  rw [boxR, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  omega

lemma square_subset_box (z : Plane) (s : ℝ) : ∃ j : ℕ, Local.square z s ⊆ box j := by
  obtain ⟨j, hj⟩ := exists_nat_ge (‖z‖ + s)
  refine ⟨j, fun x hx => mem_box'.mpr fun i => ?_⟩
  have h1 := abs_le.mp (abs_coord_le z i)
  have h2 := hx i
  have h3 : 0 < s := by linarith
  constructor <;> linarith

lemma cnt_ib {j : ℕ} {r : ℤ × ℤ} (h : r ∈ boxR j) (S : Config) : cnt (ib j S) r = cnt S r := by
  unfold cnt ib
  rw [S.meas_inn (measurableSet_box j), Measure.restrict_apply (measurableSet_cell r),
    inter_eq_left.mpr (cell_subset_box h)]

lemma ib_out (R : ℕ) (S : Config) (Λ : Set Plane) : (ib R S).out Λ = ib R (S.out Λ) := by
  apply Config.ext'
  rw [ib_carrier]
  change (ib R S).1 \ Λ = (S.1 \ Λ) ∩ box R
  rw [ib_carrier]
  ext y; simp only [mem_diff, mem_inter_iff]; tauto

lemma ib_jn_ib {k R : ℕ} (h : k ≤ R) (ξ T : Config) : ib k (jn (ib R ξ) T) = ib k (jn ξ T) := by
  apply Config.ext'
  rw [ib_carrier, ib_carrier]
  change (T.1 ∪ (ib R ξ).1) ∩ box k = (T.1 ∪ ξ.1) ∩ box k
  rw [ib_carrier, union_inter_distrib_right, union_inter_distrib_right, inter_assoc,
    inter_eq_right.mpr (box_mono h)]

lemma locEvent_ib (M : ℕ) (B : Set Config) :
    (fun S : Config => S.inn (Metric.closedBall 0 (M : ℝ))) ⁻¹' B =
      ib M ⁻¹' ((fun S : Config => S.inn (Metric.closedBall 0 (M : ℝ))) ⁻¹' B) := by
  ext S
  simp only [mem_preimage, ib, inn_inn (ball_subset_box le_rfl)]

/-- Limits of laws which satisfy the DLR equations in large squares are Gibbs states. -/
theorem gibbs_of_limit (hn : 2 < n) (hm : n < m) (hβ : 0 < β) {P : ℕ → Measure Config}
    (hP : ∀ L, IsLocal m n β μ (P L)) (hd : ∀ (L : ℕ) (z : Plane) (s : ℝ), 0 < s →
      Local.square z s ⊆ box L → DLRat m n β μ (P L) z s) :
    ∃ P' : Measure Config, IsGibbs m n β μ P' := by
  classical
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hprob : ∀ L, IsProbabilityMeasure (P L) := fun L => (hP L).prob
  -- the limit
  obtain ⟨P', U, hP', hU, hlim⟩ := exists_limit P hprob (fun j => by
    obtain ⟨C, hC, h⟩ := domination hn hm hβ μ j
    exact ⟨C, hC, fun L hL A hA => h (P L) (hP L) (hd L _ _ (by positivity) (box_mono hL)) A hA⟩)
  -- the counts
  have hTf : ∀ᵐ S ∂P', Tf n S 0 ≠ ⊤ := by
    obtain ⟨C, hC, h⟩ := exp_sqL hn hm hβ μ (κ := 1) zero_le_one
    have h1 : ∀ r, ∫⁻ S, cnt S r ∂P' ≤ ENNReal.ofReal C := by
      intro r
      obtain ⟨j, hj⟩ := exists_boxR r
      have h2 := lintegral_le_liminf (hlim j) (measurable_cnt r) (b := ENNReal.ofReal C)
        (Eventually.of_forall fun L => ?_)
      · simpa only [cnt_ib hj] using h2
      · simp only [cnt_ib hj]
        refine (lintegral_mono_ae ?_).trans (h (P L) (hP L) r)
        filter_upwards [(hP L).tf r] with S hS
        refine (cnt_le_Tf n S r).trans ?_
        rw [← ENNReal.ofReal_toReal hS]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        have h3 := Real.add_one_le_exp (1 * (Tf n S r).toReal ^ 2)
        nlinarith [sq_nonneg ((Tf n S r).toReal - 1), sq_nonneg (Tf n S r).toReal]
    have h2 : ∫⁻ S, Tf n S 0 ∂P' ≠ ⊤ := by
      unfold Tf
      rw [lintegral_tsum fun r => ((measurable_cnt r).const_mul _).aemeasurable]
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (kap_ne_top hn) (ENNReal.ofReal_ne_top (r := C))) ?_
      rw [← tsum_kw n 0, ← ENNReal.tsum_mul_right]
      refine ENNReal.tsum_le_tsum fun r => ?_
      rw [lintegral_const_mul _ (measurable_cnt r)]
      exact mul_le_mul_right (h1 r) _
    filter_upwards [ae_lt_top (measurable_Tf n 0) h2] with S hS using hS.ne
  have hnbout : ∀ {S : Config}, Tf n S 0 ≠ ⊤ → ∀ (Λ : Set Plane) (a : Plane), nb n (S.out Λ) a ≠ ⊤ :=
    fun hS Λ a => nb_ne_top_of_Tf0 hn0 (ne_top_of_le_ne_top hS (Tf_mono n diff_subset 0)) a
  refine ⟨P', hP', fun z s _ => ?_, fun z s hs => ?_⟩
  · obtain ⟨j, hj⟩ := square_subset_box z s
    filter_upwards [hTf] with S hS
    exact (zq_ne_top_iff hn hm β μ (measurableSet_square z s) _).mp
      (zq_ne_top hn hm hβ.le μ hj (hnbout hS _))
  -- the DLR equation
  set Λ := Local.square z s with hΛdef
  have hΛ : MeasurableSet Λ := measurableSet_square z s
  obtain ⟨j, hj⟩ := square_subset_box z s
  obtain ⟨κ, hκ, htr⟩ := gk_trunc hn hm hβ.le μ j
  obtain ⟨δ, hδ0, hδ⟩ := Hf_mean hn hm hβ μ hκ j
  have hKm : Measurable fun S : Config => gk m n β μ Λ (S.out Λ) :=
    (measurable_gk m n β μ Λ).comp (Config.measurable_out hΛ)
  set ν : Measure Config := P'.bind fun S => gk m n β μ Λ (S.out Λ) with hν
  have hdisj : ∀ S : Config, Disjoint (S.out Λ).1 Λ := fun S => disjoint_sdiff_left
  have key : ∀ (k : ℕ) (A : Set Config), MeasurableSet A → ν (ib k ⁻¹' A) ≤ P' (ib k ⁻¹' A) := by
    intro k A hA
    have hAk : MeasurableSet (ib k ⁻¹' A) := measurable_ib k hA
    set f : Config → ℝ≥0∞ := (ib k ⁻¹' A).indicator 1 with hf
    have hfm : Measurable f := measurable_one.indicator hAk
    have hf1 : ∀ S, f S ≤ 1 := fun S => indicator_le_self' (fun _ _ => zero_le) S
    have hfib : ∀ S T : Config, ib k S = ib k T → f S = f T := by
      intro S T h
      have h1 : S ∈ ib k ⁻¹' A ↔ T ∈ ib k ⁻¹' A := by rw [mem_preimage, mem_preimage, h]
      by_cases h2 : S ∈ ib k ⁻¹' A
      · rw [hf, indicator_of_mem h2, indicator_of_mem (h1.mp h2)]; rfl
      · rw [hf, indicator_of_notMem h2, indicator_of_notMem fun h3 => h2 (h1.mpr h3)]
    set g : Config → ℝ≥0∞ := fun S => ∫⁻ S', f S' ∂gk m n β μ Λ (S.out Λ) with hg
    have hgm : Measurable g := (measurable_lintegral_gk m n β μ Λ hfm).comp (Config.measurable_out hΛ)
    set H : ℕ → Config → ℝ≥0∞ := fun R S => ∫⁻ S', Hf n β κ Λ R S' ∂gk m n β μ Λ (S.out Λ) with hH
    have hHm : ∀ R, Measurable (H R) := fun R =>
      (measurable_lintegral_gk m n β μ Λ (measurable_Hf n β κ hΛ R)).comp (Config.measurable_out hΛ)
    have hcomp : ∀ {R : ℕ}, j + 1 ≤ R → k ≤ R → ∀ {S : Config}, Tf n S 0 ≠ ⊤ →
        g (ib R S) ≤ g S + 2 * H R S ∧ g S ≤ g (ib R S) + 2 * H R S := by
      intro R hjR hkR S hS
      have h1 := htr hΛ hj hjR (hnbout hS Λ) (hdisj S) hfm hf1 fun N y _ =>
        hfib _ _ (ib_jn_ib hkR _ _)
      simp only [hg, hH]
      rw [ib_out]
      exact h1
    -- finite volume
    have hstep2 : ∀ᶠ R in atTop, ∫⁻ S, g (ib R S) ∂P' ≤ P' (ib k ⁻¹' A) + 2 * δ R := by
      filter_upwards [hδ, eventually_ge_atTop (j + 1), eventually_ge_atTop k] with R hR hjR hkR
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      refine lintegral_le_liminf (hlim R) hgm ?_
      have hlt : P' (ib k ⁻¹' A) < P' (ib k ⁻¹' A) + ε :=
        ENNReal.lt_add_right (measure_ne_top _ _) (ENNReal.coe_ne_zero.mpr hε.ne')
      filter_upwards [(hlim k A hA).eventually (gt_mem_nhds hlt),
        hU (eventually_ge_atTop R)] with L hL1 hL2
      have hdL := (dlrAt_iff hn hm z s).mp (hd L z s hs (hj.trans (box_mono (by omega))))
      calc ∫⁻ S, g (ib R S) ∂P L ≤ ∫⁻ S, (g S + 2 * H R S) ∂P L := by
            refine lintegral_mono_ae ?_
            filter_upwards [(hP L).tf 0] with S hS using (hcomp hjR hkR hS).1
        _ = P L (ib k ⁻¹' A) + 2 * ∫⁻ S, Hf n β κ Λ R S ∂P L := by
            rw [lintegral_add_left hgm, lintegral_const_mul _ (hHm R), ← lintegral_indicator_one hAk,
              hdL _ hfm, hdL _ (measurable_Hf n β κ hΛ R)]
        _ ≤ P' (ib k ⁻¹' A) + ε + 2 * δ R :=
            add_le_add hL1.le (mul_le_mul_right (hR (P L) (hP L) hj) _)
        _ = _ := by ring
    -- the limit of the truncations
    have hstep1 : ∀ᵐ S ∂P', g S ≤ liminf (fun R => g (ib R S)) atTop := by
      filter_upwards [hTf] with S hS
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      rw [← tsub_le_iff_right]
      refine le_liminf_of_le (by isBoundedDefault) ?_
      have h0 : Tendsto (fun R => 2 * H R S) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul (a := 2)
          (Hf_tendsto hn hm hβ.le μ κ hΛ hj (hnbout hS Λ) (hdisj S)) (Or.inr ENNReal.ofNat_ne_top)
        rwa [mul_zero] at this
      filter_upwards [h0.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr hε)),
        eventually_ge_atTop (j + 1), eventually_ge_atTop k] with R hR hjR hkR
      rw [tsub_le_iff_right]
      exact (hcomp hjR hkR hS).2.trans (add_le_add_right hR.le _)
    calc ν (ib k ⁻¹' A) = ∫⁻ S, g S ∂P' := by
          rw [hν, Measure.bind_apply hAk hKm.aemeasurable]
          simp only [hg, hf, lintegral_indicator_one hAk]
      _ ≤ ∫⁻ S, liminf (fun R => g (ib R S)) atTop ∂P' := lintegral_mono_ae hstep1
      _ ≤ liminf (fun R => ∫⁻ S, g (ib R S) ∂P') atTop :=
          lintegral_liminf_le fun R => hgm.comp (measurable_ib R)
      _ ≤ liminf (fun R => P' (ib k ⁻¹' A) + 2 * δ R) atTop := liminf_le_liminf hstep2
      _ = P' (ib k ⁻¹' A) := by
          have h1 := ENNReal.Tendsto.const_mul (a := 2) hδ0 (Or.inr ENNReal.ofNat_ne_top)
          have h2 := h1.const_add (P' (ib k ⁻¹' A))
          rw [mul_zero, add_zero] at h2
          exact h2.liminf_eq
  have hνp : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [hν, Measure.bind_apply MeasurableSet.univ hKm.aemeasurable, ← measure_univ (μ := P'),
      ← lintegral_one]
    refine lintegral_congr_ae ?_
    filter_upwards [hTf] with S hS
    exact gk_univ m n β μ Λ _ (zq_ne_zero hn hm β μ hΛ _) (zq_ne_top hn hm hβ.le μ hj (hnbout hS Λ))
  have heq : ν = P' := by
    refine ext_of_generate_finite locEvents generateFrom_locEvents isPiSystem_locEvents ?_
      (by rw [measure_univ, measure_univ])
    rintro _ ⟨M, B, hB, rfl⟩
    have hBm : MeasurableSet ((fun S : Config => S.inn (Metric.closedBall 0 (M : ℝ))) ⁻¹' B) :=
      Config.measurable_inn measurableSet_closedBall hB
    rw [locEvent_ib]
    set B' := (fun S : Config => S.inn (Metric.closedBall 0 (M : ℝ))) ⁻¹' B with hB'
    refine le_antisymm (key M B' hBm) ?_
    have h1 := key M B'ᶜ hBm.compl
    rw [preimage_compl, prob_compl_eq_one_sub (measurable_ib M hBm),
      prob_compl_eq_one_sub (measurable_ib M hBm)] at h1
    exact (ENNReal.sub_le_sub_iff_left prob_le_one ENNReal.one_ne_top).mp h1
  refine (dlrAt_iff hn hm z s).mpr fun f hf => ?_
  conv_lhs => rw [← heq]
  rw [hν, Measure.lintegral_bind hKm.aemeasurable hf.aemeasurable]

/-- Section 11.5: Gibbs states exist. -/
theorem gibbsExists : GibbsExists := fun _ _ _ μ hn hm hβ =>
  gibbs_of_limit hn hm hβ (fun L => free_isLocal hn hm hβ.le μ L)
    fun _ _ _ _ h => free_dlr hn hm hβ.le μ h

end LJ.Exp
