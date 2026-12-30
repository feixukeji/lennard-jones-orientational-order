import Orient.PerLim.Integrals

/-! Adapt `LJ.Exp.gibbs_of_limit` to approximate finite-volume equations.
The approximation is one-sided, and only needed for local events. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped ENNReal
namespace Orient.PerLim

variable {m n β μ : ℝ} {Q : ℕ → Measure Config} {P : Measure Config} {U : Ultrafilter ℕ}

def resample (m n β μ : ℝ) (Λ : Set Plane) (f : Config → ℝ≥0∞) (S : Config) :=
  ∫⁻ T, f T ∂gk m n β μ Λ (S.out Λ)

lemma measurable_resample (m n β μ : ℝ) {Λ : Set Plane} (hΛ : MeasurableSet Λ)
    {f : Config → ℝ≥0∞} (hf : Measurable f) : Measurable (resample m n β μ Λ f) :=
  (measurable_lintegral_gk m n β μ Λ hf).comp (Config.measurable_out hΛ)

def ApproxDLR (m n β μ : ℝ) (Q : ℕ → Measure Config) : Prop :=
  ∀ z s, 0 < s → ∀ k (A : Set Config), MeasurableSet A →
    ∃ δ : ℕ → ℝ≥0∞, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ R in atTop, ∀ᶠ i in atTop,
      (∫⁻ S, resample m n β μ (Local.square z s) ((ib k ⁻¹' A).indicator 1) (ib R S) ∂Q i) ≤
        Q i (ib k ⁻¹' A) + δ R

lemma LocalLimit.tempered (h : LocalLimit Q P U) (hn : 2 < n) (ht : Tails n Q) :
    ∀ᵐ S ∂P, Tf n S 0 ≠ ⊤ := by
  obtain ⟨C,_,hC⟩ := ht.exp 1 zero_le_one
  have h1 : ∀ r, ∫⁻ S, cnt S r ∂P ≤ ENNReal.ofReal C := by
    intro r
    obtain ⟨j,hj⟩ := exists_boxR r
    have hb : ∀ᶠ i in U, ∫⁻ S, cnt (ib j S) r ∂Q i ≤ ENNReal.ofReal C := by
      simp only [cnt_ib hj]
      refine Eventually.of_forall fun i => le_trans (lintegral_mono_ae ?_) (hC i r)
      filter_upwards [ht.tf i r] with S hS
      refine (cnt_le_Tf n S r).trans ?_
      rw [← ENNReal.ofReal_toReal hS]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      nlinarith [Real.add_one_le_exp (1 * (Tf n S r).toReal ^ 2),
        sq_nonneg ((Tf n S r).toReal - 1), sq_nonneg (Tf n S r).toReal]
    simpa only [cnt_ib hj] using lintegral_le_liminf (h.lim j) (measurable_cnt r) hb
  have h2 : ∫⁻ S, Tf n S 0 ∂P ≠ ⊤ := by
    unfold Tf
    rw [lintegral_tsum fun r => ((measurable_cnt r).const_mul _).aemeasurable]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (kap_ne_top hn)
      (ENNReal.ofReal_ne_top (r := C))) ?_
    rw [← tsum_kw n 0, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun r => ?_
    rw [lintegral_const_mul _ (measurable_cnt r)]
    exact mul_le_mul_right (h1 r) _
  filter_upwards [ae_lt_top (measurable_Tf n 0) h2] with S hS using hS.ne

private lemma resample_le_liminf (hn : 2 < n) (hm : n < m) (hb : 0 < β)
    (μ : ℝ) {Λ : Set Plane} (hΛ : MeasurableSet Λ) {j : ℕ} (hj : Λ ⊆ box j)
    {k : ℕ} {A : Set Config} (hA : MeasurableSet A) {S : Config} (hS : Tf n S 0 ≠ ⊤) :
    let g := resample m n β μ Λ ((ib k ⁻¹' A).indicator 1)
    g S ≤ liminf (fun R => g (ib R S)) atTop := by
  intro g
  obtain ⟨κ,_,htr⟩ := gk_trunc hn hm hb.le μ j
  have hξ : ∀ a, nb n (S.out Λ) a ≠ ⊤ :=
    nb_ne_top_of_Tf0 (by linarith) (ne_top_of_le_ne_top hS (Tf_mono n sdiff_subset 0))
  have hd : Disjoint (S.out Λ).val Λ := disjoint_sdiff_left
  have h0 := ENNReal.Tendsto.const_mul (a := 2)
    (Hf_tendsto hn hm hb.le μ κ hΛ hj hξ hd) (Or.inr ENNReal.ofNat_ne_top)
  rw [mul_zero] at h0
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [← tsub_le_iff_right]
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h0.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr hε)),
    eventually_ge_atTop (j + 1), eventually_ge_atTop k] with R hR hjR hkR
  have key := htr hΛ hj hjR hξ hd
    (measurable_one.indicator (measurable_ib k hA))
    (fun S => indicator_le_self' (fun _ _ => zero_le) S) (fun N y _ => by
      have e : jn (ib R (S.out Λ)) (cf y) ∈ ib k ⁻¹' A ↔ jn (S.out Λ) (cf y) ∈ ib k ⁻¹' A := by
        rw [mem_preimage,mem_preimage,ib_jn_ib hkR]
      by_cases a : jn (S.out Λ) (cf y) ∈ ib k ⁻¹' A
      · rw [indicator_of_mem (e.mpr a),indicator_of_mem a]; rfl
      · rw [indicator_of_notMem (mt e.mp a),indicator_of_notMem a])
  rw [tsub_le_iff_right]
  unfold g resample
  rw [ib_out]
  exact key.2.trans (add_le_add_right hR.le _)

lemma LocalLimit.resample_le (h : LocalLimit Q P U) (hn : 2 < n) (hm : n < m)
    (hb : 0 < β) (ht : Tails n Q) (hd : ApproxDLR m n β μ Q)
    (z : Plane) (s : ℝ) (hs : 0 < s) (k : ℕ) (A : Set Config) (hA : MeasurableSet A) :
    (∫⁻ S, resample m n β μ (Local.square z s) ((ib k ⁻¹' A).indicator 1) S ∂P) ≤
      P (ib k ⁻¹' A) := by
  have := h.prob
  let g := resample m n β μ (Local.square z s) ((ib k ⁻¹' A).indicator 1)
  have hΛ := measurableSet_square z s
  obtain ⟨j,hj⟩ := square_subset_box z s
  have mg : Measurable g := measurable_resample _ _ _ _ hΛ
    (measurable_one.indicator (measurable_ib k hA))
  obtain ⟨δ,hδ0,hδ⟩ := hd z s hs k A hA
  have hstep : ∀ᶠ R in atTop, ∫⁻ S, g (ib R S) ∂P ≤ P (ib k ⁻¹' A) + δ R := by
    filter_upwards [hδ] with R hR
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    refine lintegral_le_liminf (h.lim R) mg ?_
    have hlt : P (ib k ⁻¹' A) < P (ib k ⁻¹' A) + ε :=
      ENNReal.lt_add_right (measure_ne_top _ _) (ENNReal.coe_ne_zero.mpr hε.ne')
    filter_upwards [(h.lim k A hA).eventually (gt_mem_nhds hlt), h.top hR] with i hi hi'
    exact hi'.trans ((add_le_add_left hi.le _).trans (by rw [add_right_comm]))
  calc
    _ ≤ ∫⁻ S, liminf (fun R => g (ib R S)) atTop ∂P := lintegral_mono_ae
      ((h.tempered hn ht).mono fun _ hS => resample_le_liminf hn hm hb μ hΛ hj hA hS)
    _ ≤ liminf (fun R => ∫⁻ S, g (ib R S) ∂P) atTop :=
      lintegral_liminf_le fun R => mg.comp (measurable_ib R)
    _ ≤ liminf (fun R => P (ib k ⁻¹' A) + δ R) atTop := liminf_le_liminf hstep
    _ = _ := by simpa using (hδ0.const_add (P (ib k ⁻¹' A))).liminf_eq

theorem LocalLimit.gibbs (h : LocalLimit Q P U) (hn : 2 < n) (hm : n < m)
    (hb : 0 < β) (ht : Tails n Q) (hd : ApproxDLR m n β μ Q) :
    Exp.IsGibbs m n β μ P := by
  have := h.prob
  have hnb : ∀ {S : Config}, Tf n S 0 ≠ ⊤ → ∀ Λ a, nb n (S.out Λ) a ≠ ⊤ :=
    fun hS Λ => nb_ne_top_of_Tf0 (by linarith) (ne_top_of_le_ne_top hS (Tf_mono n sdiff_subset 0))
  refine ⟨h.prob, fun z s _ => ?_, fun z s hs => ?_⟩
  · obtain ⟨j,hj⟩ := square_subset_box z s
    filter_upwards [h.tempered hn ht] with S hS
    exact (zq_ne_top_iff hn hm β μ (measurableSet_square z s) _).mp
      (zq_ne_top hn hm hb.le μ hj (hnb hS _))
  let Λ := Local.square z s
  have hΛ : MeasurableSet Λ := measurableSet_square z s
  obtain ⟨j,hj⟩ := square_subset_box z s
  have hKm : Measurable fun S : Config => gk m n β μ Λ (S.out Λ) :=
    (measurable_gk m n β μ Λ).comp (Config.measurable_out hΛ)
  let ν := P.bind fun S => gk m n β μ Λ (S.out Λ)
  have key (k : ℕ) (A : Set Config) (hA : MeasurableSet A) :
      ν (ib k ⁻¹' A) ≤ P (ib k ⁻¹' A) := by
    have hh := h.resample_le hn hm hb ht hd z s hs k A hA
    unfold ν
    rw [Measure.bind_apply (measurable_ib k hA) hKm.aemeasurable]
    simpa only [resample, lintegral_indicator_one (measurable_ib k hA)] using hh
  have hνp : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    unfold ν
    rw [Measure.bind_apply MeasurableSet.univ hKm.aemeasurable, ← measure_univ (μ := P),
      ← lintegral_one]
    refine lintegral_congr_ae ?_
    filter_upwards [h.tempered hn ht] with S hS
    exact gk_univ m n β μ Λ _ (zq_ne_zero hn hm β μ hΛ _) (zq_ne_top hn hm hb.le μ hj (hnb hS Λ))
  have heq : ν = P := by
    refine ext_of_generate_finite locEvents generateFrom_locEvents isPiSystem_locEvents ?_
      (by rw [measure_univ, measure_univ])
    rintro _ ⟨M,B,hB,rfl⟩
    let B' := (fun S : Config => S.inn (Metric.closedBall 0 (M : ℝ))) ⁻¹' B
    have hBm : MeasurableSet B' := Config.measurable_inn measurableSet_closedBall hB
    rw [locEvent_ib]
    refine le_antisymm (key M B' hBm) ?_
    have h1 := key M B'ᶜ hBm.compl
    rw [preimage_compl, prob_compl_eq_one_sub (measurable_ib M hBm),
      prob_compl_eq_one_sub (measurable_ib M hBm)] at h1
    exact (ENNReal.sub_le_sub_iff_left prob_le_one ENNReal.one_ne_top).mp h1
  refine (dlrAt_iff hn hm z s).mpr fun f hf => ?_
  conv_lhs => rw [← heq]
  unfold ν
  rw [Measure.lintegral_bind hKm.aemeasurable hf.aemeasurable]

end Orient.PerLim
