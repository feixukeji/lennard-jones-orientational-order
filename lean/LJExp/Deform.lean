import LJExp.Shift
import LJExp.Second
import LJExp.Cutoff

/-!
# The deformation `x ↦ x + λ_R(x) w`

It is injective with Jacobian `1 + w · ∇λ_R` for large `R`, and the corresponding change of
variables in the conditional integral.  Measurability of the Boltzmann factor in the inner points.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace LJ.Exp

open LJ LJ.Local

variable {m n β μ : ℝ}

/-! ### Measurability in the inner points -/

lemma measurable_V' (m n : ℝ) : Measurable (Gen.V m n) := by
  unfold Gen.V
  exact (((measurable_id.pow_const (-m)).const_mul n).sub
    ((measurable_id.pow_const (-n)).const_mul m)).div_const _

lemma measurable_nb (n : ℝ) (ξ : Config) : Measurable fun a : Plane => nb n ξ a :=
  Config.measurable_lintegral (α := Plane) (c := fun _ => ξ) measurable_const
    (f := fun a y => ENNReal.ofReal (kd n (a - y)))
    ((measurable_kd n).comp (measurable_fst.sub measurable_snd)).ennreal_ofReal

/-- The interaction with a configuration. -/
noncomputable def wx (m n : ℝ) (ξ : Config) (a : Plane) : ℝ := ∑' y : ξ.1, Gen.V m n (dist a y.1)

lemma measurable_wx (hn : 2 < n) (hm : n < m) (ξ : Config) : Measurable (wx m n ξ) := by
  classical
  set A : Plane → ℝ≥0∞ := fun a => ∫⁻ y, ENNReal.ofReal (Gen.V m n (dist a y)) ∂ξ.meas with hA
  set B : Plane → ℝ≥0∞ := fun a => ∫⁻ y, ENNReal.ofReal (-Gen.V m n (dist a y)) ∂ξ.meas with hB
  have hd : Measurable fun q : Plane × Plane => dist q.1 q.2 := measurable_fst.dist measurable_snd
  have hAm : Measurable A := Config.measurable_lintegral (α := Plane) (c := fun _ => ξ)
    measurable_const (f := fun a y => ENNReal.ofReal (Gen.V m n (dist a y)))
    ((measurable_V' m n).comp hd).ennreal_ofReal
  have hBm : Measurable B := Config.measurable_lintegral (α := Plane) (c := fun _ => ξ)
    measurable_const (f := fun a y => ENNReal.ofReal (-Gen.V m n (dist a y)))
    ((measurable_V' m n).comp hd).neg.ennreal_ofReal
  have e : wx m n ξ = fun a => if nb n ξ a = ⊤ then 0 else (A a).toReal - (B a).toReal := by
    funext a
    by_cases h : nb n ξ a = ⊤
    · rw [if_pos h]
      exact tsum_eq_zero_of_not_summable fun hs => (summable_iff hn hm ξ a).mp hs h
    · rw [if_neg h]
      have hs := (summable_iff hn hm ξ a).mpr h
      have h1 : Summable fun y : ξ.1 => max (Gen.V m n (dist a y.1)) 0 :=
        Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
          (fun y => max_le (le_abs_self _) (abs_nonneg _)) hs.abs
      have h2 : Summable fun y : ξ.1 => max (-Gen.V m n (dist a y.1)) 0 :=
        Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
          (fun y => max_le (neg_le_abs _) (abs_nonneg _)) hs.abs
      have eA : (A a).toReal = ∑' y : ξ.1, max (Gen.V m n (dist a y.1)) 0 := by
        simp only [hA]
        rw [ξ.lintegral_meas, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
        exact tsum_congr fun y => ENNReal.toReal_ofReal'
      have eB : (B a).toReal = ∑' y : ξ.1, max (-Gen.V m n (dist a y.1)) 0 := by
        simp only [hB]
        rw [ξ.lintegral_meas, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
        exact tsum_congr fun y => ENNReal.toReal_ofReal'
      rw [eA, eB, ← h1.tsum_sub h2]
      refine tsum_congr fun y => ?_
      rcases le_total 0 (Gen.V m n (dist a y.1)) with h0 | h0
      · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
  rw [e]
  exact Measurable.ite (measurable_nb n ξ (measurableSet_singleton ⊤)) measurable_const
    (hAm.ennreal_toReal.sub hBm.ennreal_toReal)

/-- The exponent in the Boltzmann factor. -/
noncomputable def ham (m n μ : ℝ) (ξ : Config) {N : ℕ} (x : Fin N → Plane) : ℝ :=
  Gen.energy m n x + ∑ i, wx m n ξ (x i) - μ * N

lemma gWeight_eq (hn : 2 < n) (hm : n < m) {ξ : Config} (hξ : ∀ a, nb n ξ a ≠ ⊤) {N : ℕ}
    (x : Fin N → Plane) : gWeight m n β μ ξ x = ENNReal.ofReal (Real.exp (-β * ham m n μ ξ x)) := by
  unfold gWeight
  rw [if_pos fun k => (summable_iff hn hm ξ (x k)).mpr (hξ _)]
  rfl

lemma measurable_ham (hn : 2 < n) (hm : n < m) (ξ : Config) (N : ℕ) :
    Measurable fun x : Fin N → Plane => ham m n μ ξ x := by
  unfold ham Gen.energy
  refine ((Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_).add
    (Finset.measurable_sum _ fun i _ => ?_)).sub measurable_const
  · exact (measurable_V' m n).comp ((measurable_pi_apply i).dist (measurable_pi_apply j))
  · exact (measurable_wx hn hm ξ).comp (measurable_pi_apply i)

/-- Adding points is measurable almost everywhere. -/
lemma aemeasurable_add (ξ : Config) (N : ℕ) :
    AEMeasurable (fun x : Fin N → Plane => ξ.add x) volume := by
  classical
  set E : Set (Fin N → Plane) := {x | (∀ i j, i ≠ j → x i ≠ x j) ∧ ∀ i, x i ∉ ξ.1} with hE
  have hEm : MeasurableSet E := by
    have h1 : E = (⋂ i, ⋂ j, ⋂ _ : i ≠ j, {x : Fin N → Plane | x i ≠ x j}) ∩
        ⋂ i, {x : Fin N → Plane | x i ∉ ξ.1} := by
      ext x; simp [hE]
    rw [h1]
    refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl).inter
      (MeasurableSet.iInter fun i => ?_)
    have h2 := (measurable_pi_apply i : Measurable fun x : Fin N → Plane => x i)
      ξ.measurableSet_carrier.compl
    exact h2
  have hEae : ∀ᵐ x : Fin N → Plane, x ∈ E := by
    have h1 : ∀ i : Fin N, ∀ᵐ x : Fin N → Plane, x i ∉ ξ.1 := by
      intro i
      have h2 : volume ξ.1 = 0 := ξ.countable.measure_zero _
      exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => (volume : Measure Plane)) i).ae
        (p := fun y => y ∉ ξ.1) (measure_eq_zero_iff_ae_notMem.mp h2)
    filter_upwards [ae_injective N, ae_all_iff.mpr h1] with x hx1 hx2
    exact ⟨fun i j hij h => hij (hx1 h), hx2⟩
  refine ⟨fun x => if x ∈ E then ξ.add x else ξ, ?_, ?_⟩
  · refine Config.measurable_of_meas fun B hB => ?_
    have h1 : ∀ x : Fin N → Plane, (if x ∈ E then ξ.add x else ξ).meas B =
        ξ.meas B + if x ∈ E then ∑ i, B.indicator (1 : Plane → ℝ≥0∞) (x i) else 0 := by
      intro x
      by_cases hx : x ∈ E
      · rw [if_pos hx, if_pos hx]
        have hxi : Function.Injective x := fun i j h => by
          by_contra hij; exact hx.1 i j hij h
        have hr : (range x).Finite := finite_range x
        have hd : Disjoint (B ∩ range x) (B ∩ ξ.1) := by
          refine Set.disjoint_left.mpr ?_
          rintro _ ⟨-, ⟨i, rfl⟩⟩ ⟨-, h⟩
          exact hx.2 i h
        rw [(ξ.add x).meas_apply hB, ξ.meas_apply hB]
        change Measure.count (B ∩ (range x ∪ ξ.1)) = _
        rw [inter_union_distrib_left, measure_union hd (hB.inter ξ.measurableSet_carrier), add_comm]
        congr 1
        obtain ⟨T, hT⟩ : ∃ T : Config, T.1 = range x :=
          ⟨⟨range x, fun r => hr.subset inter_subset_left⟩, rfl⟩
        have h2 := Config.lintegral_of_range hxi hT (B.indicator 1)
        rw [lintegral_indicator_one hB, T.meas_apply hB, hT] at h2
        exact h2
      · rw [if_neg hx, if_neg hx, add_zero]
    simp only [h1]
    refine measurable_const.add (Measurable.ite hEm ?_ measurable_const)
    exact Finset.measurable_sum _ fun i _ =>
      (measurable_one.indicator hB).comp (measurable_pi_apply i)
  · filter_upwards [hEae] with x hx
    rw [if_pos hx]

/-! ### The deformation -/

/-- `x + λ_R(x) w`. -/
noncomputable def df (R : ℝ) (w x : Plane) : Plane := x + lam R x • w

/-- The Jacobian. -/
noncomputable def jac (R : ℝ) (w x : Plane) : ℝ := 1 + fderiv ℝ (lam R) x w

/-- The derivative of the deformation. -/
noncomputable def ddf (R : ℝ) (w x : Plane) : Plane →L[ℝ] Plane :=
  ContinuousLinearMap.id ℝ Plane + (fderiv ℝ (lam R) x).smulRight w

lemma hasFDerivAt_df (R : ℝ) (w x : Plane) : HasFDerivAt (df R w) (ddf R w x) x := by
  have hd : HasFDerivAt (lam R) (fderiv ℝ (lam R) x) x :=
    ((contDiff_lam R).differentiable (by norm_num) x).hasFDerivAt
  exact (hasFDerivAt_id x).add (hd.smul_const w)

lemma det_ddf (R : ℝ) (w x : Plane) : (ddf R w x).det = jac R w x := by
  have h := LinearMap.transvection.det (fderiv ℝ (lam R) x : Plane →ₗ[ℝ] ℝ) w
  rw [ContinuousLinearMap.det, jac]
  refine Eq.trans (congrArg LinearMap.det ?_) h
  ext y i
  simp [ddf, LinearMap.transvection.apply]

lemma continuous_jac (R : ℝ) (w : Plane) : Continuous (jac R w) :=
  continuous_const.add (((contDiff_lam R).continuous_fderiv (by norm_num)).clm_apply continuous_const)

lemma continuous_df (R : ℝ) (w : Plane) : Continuous (df R w) :=
  continuous_id.add ((contDiff_lam R).continuous.smul continuous_const)

section large

variable {K R : ℝ} (hK : 0 < K)
  (hlip : ∀ s t : ℝ, |Real.smoothTransition s - Real.smoothTransition t| ≤ K * |s - t|)
  (hR : 0 < R) {w : Plane} (hw : 10 * K * ‖w‖ ≤ R)

include hK hR hw in
lemma ratio_le : K / R * ‖w‖ ≤ 1 / 10 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hR]; linarith

include hK hlip hR hw in
lemma smul_lam_le (x y : Plane) : ‖(lam R x - lam R y) • w‖ ≤ ‖x - y‖ / 2 := by
  have h1 := lam_lip hK hlip hR x y
  have h2 := ratio_le hK hR hw
  rw [norm_smul, Real.norm_eq_abs]
  have h3 := mul_le_mul_of_nonneg_right h1 (norm_nonneg w)
  have h4 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (x - y))
  nlinarith [norm_nonneg (x - y)]

lemma df_sub (x y : Plane) : df R w x - df R w y = x - y + (lam R x - lam R y) • w := by
  unfold df; rw [sub_smul]; abel

include hK hlip hR hw in
lemma df_injective : Function.Injective (df R w) := by
  intro x y h
  have h1 := df_sub (R := R) (w := w) x y
  rw [h, sub_self] at h1
  have h2 := smul_lam_le hK hlip hR hw x y
  have h3 : ‖x - y‖ = ‖(lam R x - lam R y) • w‖ := by
    rw [eq_neg_of_add_eq_zero_left h1.symm, norm_neg]
  rw [← h3] at h2
  have h4 := norm_nonneg (x - y)
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith))

include hK hlip hR hw in
lemma fderiv_app_sq (x : Plane) : (fderiv ℝ (lam R) x w) ^ 2 ≤ 1 / 4 := by
  have h1 := (fderiv ℝ (lam R) x).le_opNorm w
  have h2 := fderiv_lam_sq hK hlip hR x
  have h3 := ratio_le hK hR hw
  have h4 := bb_le_one R x
  have h0 : 0 ≤ K / R * ‖w‖ := by positivity
  have h5 : (fderiv ℝ (lam R) x w) ^ 2 ≤ ‖fderiv ℝ (lam R) x‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs (fderiv ℝ (lam R) x w), ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h6 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖w‖)
  have h7 : (K / R * ‖w‖) ^ 2 ≤ (1 / 10) ^ 2 := pow_le_pow_left₀ h0 h3 2
  have h8 : 24 * (K / R) ^ 2 * bb R x * ‖w‖ ^ 2 = 24 * (K / R * ‖w‖) ^ 2 * bb R x := by ring
  rw [h8] at h6
  have h9 : 24 * (K / R * ‖w‖) ^ 2 * bb R x ≤ 24 * (K / R * ‖w‖) ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  linarith

include hK hlip hR hw in
lemma jac_pos (x : Plane) : 0 < jac R w x := by
  have h := abs_le_of_sq_le_sq (show (fderiv ℝ (lam R) x w) ^ 2 ≤ (1 / 2) ^ 2 by
    have := fderiv_app_sq hK hlip hR hw x; linarith) (by norm_num)
  unfold jac
  linarith [(abs_le.mp h).1]

include hK hlip hR hw in
/-- Change of variables; only injectivity is used. -/
lemma lintegral_df {Λ : Set Plane} (hΛ : MeasurableSet Λ) (hT : ∀ x ∈ Λ, df R w x ∈ Λ) (N : ℕ)
    (F : (Fin N → Plane) → ℝ≥0∞) :
    ∫⁻ x in univ.pi fun _ : Fin N => Λ,
        ENNReal.ofReal (∏ i, jac R w (x i)) * F (fun i => df R w (x i)) ≤
      ∫⁻ x in univ.pi fun _ : Fin N => Λ, F x := by
  set f : (Fin N → Plane) → Fin N → Plane := fun x i => df R w (x i) with hf
  set f' : (Fin N → Plane) → (Fin N → Plane) →L[ℝ] (Fin N → Plane) := fun x =>
    ContinuousLinearMap.pi fun i => (ddf R w (x i)).comp (ContinuousLinearMap.proj i) with hf'
  have hd : ∀ x, HasFDerivAt f (f' x) x := fun x =>
    hasFDerivAt_pi.mpr fun i => (hasFDerivAt_df R w (x i)).comp
      (f := fun y : Fin N → Plane => y i) x (hasFDerivAt_apply i x)
  have hinj : Function.Injective f := fun x y h =>
    funext fun i => df_injective hK hlip hR hw (congrFun h i)
  have hS : MeasurableSet (univ.pi fun _ : Fin N => Λ) := MeasurableSet.univ_pi fun _ => hΛ
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun x _ => (hd x).hasFDerivWithinAt) hinj.injOn F
  have hdet : ∀ x, |(f' x).det| = ∏ i, jac R w (x i) := by
    intro x
    rw [hf', ContinuousLinearMap.det_pi]
    simp only [det_ddf]
    exact abs_of_pos (Finset.prod_pos fun i _ => jac_pos hK hlip hR hw (x i))
  simp only [hdet] at h
  rw [← h]
  refine lintegral_mono_set ?_
  rintro _ ⟨x, hx, rfl⟩ i -
  exact hT _ (hx i (mem_univ i))

end large

end LJ.Exp
