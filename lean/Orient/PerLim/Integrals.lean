import Orient.PerLim.Stars

/-! Setwise local limits, uniform integrability and a common subsequence. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped ENNReal
namespace Orient.PerLim

structure Tails (n : ℝ) (Q : ℕ → Measure Config) : Prop where
  prob : ∀ i, IsProbabilityMeasure (Q i)
  tf : ∀ i r, ∀ᵐ S ∂Q i, Tf n S r ≠ ⊤
  exp : ∀ a : ℝ, 0 ≤ a → ∃ C : ℝ, 0 < C ∧ ∀ i r,
    ∫⁻ S, ENNReal.ofReal (Real.exp (a * (Tf n S r).toReal ^ 2)) ∂Q i ≤ ENNReal.ofReal C

structure LocalLimit (Q : ℕ → Measure Config) (P : Measure Config) (U : Ultrafilter ℕ) : Prop where
  prob : IsProbabilityMeasure P
  top : (U : Filter ℕ) ≤ atTop
  lim : ∀ j A, MeasurableSet A →
    Tendsto (fun i => Q i (ib j ⁻¹' A)) U (𝓝 (P (ib j ⁻¹' A)))

variable {Q : ℕ → Measure Config} {P : Measure Config} {U : Ultrafilter ℕ} {n : ℝ}

lemma LocalLimit.fatou (h : LocalLimit Q P U) {f : Config → ℝ≥0∞}
    (hf : Measurable f) (hl : LocalObs f) {a : ℝ≥0∞}
    (ha : Tendsto (fun i => ∫⁻ S, f S ∂Q i) U (𝓝 a)) : ∫⁻ S, f S ∂P ≤ a := by
  obtain ⟨R,hR⟩ := hl
  obtain ⟨j,hj⟩ := exists_nat_ge R
  have e : ∀ S, f (ib j S) = f S := fun S => hR _ _ fun x hx => by
    rw [ib_carrier, mem_inter_iff, and_iff_left (ball_subset_box hj (mem_closedBall_zero_iff.mpr hx))]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε ht => ?_
  have hlt := ENNReal.lt_add_right ht.ne (ENNReal.coe_ne_zero.mpr hε.ne')
  have hb : ∀ᶠ i in U, ∫⁻ S, f (ib j S) ∂Q i ≤ a + ε := by
    simp only [e]
    exact (ha.eventually (gt_mem_nhds hlt)).mono fun _ hi => hi.le
  simpa only [e] using lintegral_le_liminf (h.lim j) hf hb

private lemma ultra (U : Ultrafilter ℕ) (a : ℕ → ℝ≥0∞) :
    ∃ b, Tendsto a U (𝓝 b) := by
  obtain ⟨b,-,hb⟩ := isCompact_univ.ultrafilter_le_nhds (U.map a) (by simp)
  exact ⟨b,hb⟩

/- The defect of `B - f` as a complement of `f` is at most `f²/B`. -/
private lemma defect {B x : ℝ} (hB : 0 < B) (hx : 0 ≤ x) :
    ENNReal.ofReal x + ENNReal.ofReal (B-x) ≤
      ENNReal.ofReal B + ENNReal.ofReal B⁻¹ * ENNReal.ofReal (x^2) := by
  rcases le_total x B with h|h
  · rw [← ENNReal.ofReal_add hx (sub_nonneg.mpr h), add_sub_cancel]
    exact le_self_add
  rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), add_zero,
    ← ENNReal.ofReal_mul (by positivity)]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_add_self
  rw [← div_eq_inv_mul, le_div_iff₀ hB, pow_two]
  exact mul_le_mul_of_nonneg_left h hx

theorem LocalLimit.integral (h : LocalLimit Q P U) (hQ : ∀ i, IsProbabilityMeasure (Q i))
    {f : Config → ℝ} (hf : Measurable f) (hl : LocalObs f) (hp : ∀ S, 0 ≤ f S)
    {C : ℝ≥0∞} (hc : C ≠ ⊤)
    (hsq : ∀ i, ∫⁻ S, ENNReal.ofReal (f S ^ 2) ∂Q i ≤ C) :
    Tendsto (fun i => ∫ S, f S ∂Q i) U (𝓝 (∫ S, f S ∂P)) := by
  have := h.prob
  let F := fun S => ENNReal.ofReal (f S)
  obtain ⟨a,ha⟩ := ultra U (fun i => ∫⁻ S, F S ∂Q i)
  obtain ⟨R,hR⟩ := hl
  have hlow := h.fatou hf.ennreal_ofReal
    ⟨R,fun S T e => congrArg ENNReal.ofReal (hR S T e)⟩ ha
  have hup (B : ℝ) (hB : 0 < B) :
      a ≤ ∫⁻ S, F S ∂P + ENNReal.ofReal B⁻¹ * C ∧ a ≠ ⊤ := by
    let G := fun S => ENNReal.ofReal (B - f S)
    have mg : Measurable G := (measurable_const.sub hf).ennreal_ofReal
    obtain ⟨b,hb⟩ := ultra U (fun i => ∫⁻ S, G S ∂Q i)
    have hbg := h.fatou mg ⟨R,fun S T e => by simp only [G, hR S T e]⟩ hb
    have hib : ENNReal.ofReal B ≤ (∫⁻ S, F S ∂P) + b := by
      refine le_trans ?_ (add_le_add_right hbg _)
      rw [← lintegral_add_right _ mg]
      conv_lhs => rw [← mul_one (ENNReal.ofReal B), ← measure_univ (μ := P), ← lintegral_const]
      apply lintegral_mono
      intro S
      exact (show ENNReal.ofReal B = ENNReal.ofReal (f S + (B - f S)) by
        rw [add_sub_cancel]).le.trans ENNReal.ofReal_add_le
    have hab : a + b ≤ ENNReal.ofReal B + ENNReal.ofReal B⁻¹ * C := by
      refine le_of_tendsto (ha.add hb) (Eventually.of_forall fun i => ?_)
      rw [← lintegral_add_right _ mg]
      refine (lintegral_mono fun S => defect hB (hp S)).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul _ (hf.pow_const 2).ennreal_ofReal]
      exact add_le_add_right (mul_le_mul_right (hsq i) _) _
    refine ⟨(ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := B))).mp ?_,
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
        ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc⟩)
        (le_self_add.trans hab)⟩
    calc a + ENNReal.ofReal B ≤ a + ((∫⁻ S, F S ∂P) + b) := add_le_add_right hib _
      _ = (∫⁻ S, F S ∂P) + (a + b) := by ac_rfl
      _ ≤ _ := (add_le_add_right hab _).trans (by rw [add_comm (ENNReal.ofReal B), add_assoc])
  have eq : a = ∫⁻ S, F S ∂P := by
    refine le_antisymm ?_ hlow
    have ht := (ENNReal.Tendsto.mul_const (b := C)
      (ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero (𝕜 := ℝ))) (Or.inr hc)).const_add
      (∫⁻ S, F S ∂P)
    rw [ENNReal.ofReal_zero, zero_mul, add_zero] at ht
    exact ge_of_tendsto ht ((eventually_gt_atTop 0).mono fun B hB => (hup B hB).1)
  have e (ν : Measure Config) : (∫ S, f S ∂ν) = (∫⁻ S, F S ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hp) hf.aestronglyMeasurable
  simp only [e, ← eq]
  exact (ENNReal.tendsto_toReal (hup 1 one_pos).2).comp ha

lemma LocalLimit.countBound (h : LocalLimit Q P U) (ht : Tails n Q) (hn : 0 ≤ n)
    {f : Config → ℝ} (hf : Measurable f) (hl : LocalObs f) (hp : ∀ S, 0 ≤ f S)
    {s : ℝ} (hb : ∀ S, f S ≤ (S.meas (Local.square 0 s)).toReal) :
    Tendsto (fun i => ∫ S, f S ∂Q i) U (𝓝 (∫ S, f S ∂P)) := by
  obtain ⟨j,hj⟩ := square_subset_box 0 s
  let a := (1 + 2 * (j : ℝ)) ^ n
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨C,_,hC⟩ := ht.exp (a^2) (sq_nonneg _)
  refine h.integral ht.prob hf hl hp (C := ENNReal.ofReal C) ENNReal.ofReal_ne_top fun i =>
    le_trans (lintegral_mono_ae ?_) (hC i 0)
  filter_upwards [ht.tf i 0] with S hS
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS)
    ((measure_mono hj).trans (meas_box_le hn j S))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le] at h1
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (hp S) ((hb S).trans h1) 2).trans ?_)
  rw [mul_pow]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

theorem LocalLimit.subsequence (h : LocalLimit Q P U) (ht : Tails n Q) (hn : 0 ≤ n)
    (ℓ q : ℝ) (hq : q ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ s : ℕ, 0 < s → Tendsto (fun j => loss ℓ q s (Q (φ j))) atTop (𝓝 (loss ℓ q s P))) ∧
      Tendsto (fun j => ∫ S, errorSq ℓ q S ∂Q (φ j)) atTop (𝓝 (∫ S, errorSq ℓ q S ∂P)) := by
  have hN := h.countBound ht hn N_meas N_local
    (fun S => by rw [N_eq]; exact ENNReal.toReal_nonneg)
    (s := 1) (fun S => (N_square S 0).le)
  have he := h.countBound ht hn (errorSq_meas ℓ q) (errorSq_local ℓ q)
    (fun S => (errorSq_bounds ℓ hq S).1) (s := 1)
    (fun S => (errorSq_bounds ℓ hq S).2.trans (N_square S 0).le)
  let F := fun ν : Measure Config => ((∫ S, errorSq ℓ q S ∂ν), fun s : ℕ => loss ℓ q s ν)
  have hf : Tendsto (fun i => F (Q i)) U (𝓝 (F P)) := by
    refine he.prodMk_nhds (tendsto_pi_nhds.mpr fun s => ?_)
    exact hN.sub (h.countBound ht hn (avg_meas ℓ q s) (avg_local ℓ q s)
      (fun _ => norm_nonneg _) (avg_le ℓ q s))
  obtain ⟨φ,hφ,hlim⟩ := (mapClusterPt_iff_ultrafilter.mpr ⟨U,h.top,hf⟩).tendsto_subseq
  exact ⟨φ,hφ,fun s _ => tendsto_pi_nhds.mp (continuous_snd.continuousAt.tendsto.comp hlim) s,
    continuous_fst.continuousAt.tendsto.comp hlim⟩

end Orient.PerLim
