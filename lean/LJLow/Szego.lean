import LJLow.SymMat

/-!
# The upper bound in Szegő's theorem

For a summable kernel `M` with a nonnegative symbol,
`log det (tm M B_N) ≤ N² (∫ log det (symb M) + ε)` for large `N`.  The proof uses the inequality
`log det G + log det S ≤ tr (G S) - n` with `S` the truncation of the kernel of `(symb M + κ)⁻¹`.
-/

namespace LJ.Low

set_option linter.unusedSectionVars false

open MeasureTheory Real Set Matrix Filter Topology

lemma quad_le_of_entries {P : Matrix (Fin 2) (Fin 2) ℝ} {C : ℝ} (h : ∀ i j, |P i j| ≤ C)
    (x : Fin 2 → ℝ) : x ⬝ᵥ P *ᵥ x ≤ 2 * C * (x ⬝ᵥ x) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_two]
  have h1 := abs_le.mp (h 0 0)
  have h2 := abs_le.mp (h 0 1)
  have h3 := abs_le.mp (h 1 0)
  have h4 := abs_le.mp (h 1 1)
  nlinarith [mul_nonneg (sub_nonneg.mpr h1.2) (sq_nonneg (x 0)),
    mul_nonneg (sub_nonneg.mpr h4.2) (sq_nonneg (x 1)),
    mul_nonneg (sub_nonneg.mpr h2.2) (sq_nonneg (x 0 + x 1)),
    mul_nonneg (sub_nonneg.mpr h3.2) (sq_nonneg (x 0 + x 1)),
    mul_nonneg (by linarith [h2.1] : 0 ≤ P 0 1 + C) (sq_nonneg (x 0 - x 1)),
    mul_nonneg (by linarith [h3.1] : 0 ≤ P 1 0 + C) (sq_nonneg (x 0 - x 1))]

lemma det_shift_ge {P : Matrix (Fin 2) (Fin 2) ℝ} (hs : Pᵀ = P) (h : ∀ x : Fin 2 → ℝ, 0 ≤ x ⬝ᵥ P *ᵥ x)
    {κ : ℝ} (hκ : 0 ≤ κ) : κ ^ 2 ≤ (P + κ • 1).det ∧ P.det ≤ (P + κ • 1).det ∧ 0 ≤ P.det := by
  have h01 : P 1 0 = P 0 1 := congrFun (congrFun hs 0) 1
  have a := h ![1, 0]
  have b := h ![0, 1]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at a b
  norm_num at a b
  have hd : 0 ≤ P 0 0 * P 1 1 - P 0 1 * P 0 1 := by
    have c := h ![P 0 1, -P 0 0]
    have d := h ![P 1 1, -P 0 1]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      h01] at c d
    by_contra hneg
    push Not at hneg
    rcases a.eq_or_lt with ha | ha
    · rcases b.eq_or_lt with hb | hb
      · have e := h ![1, 1]
        have f := h ![1, -1]
        simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          h01, ← ha, ← hb] at e f
        have : P 0 1 = 0 := by linarith
        rw [this, ← ha] at hneg; norm_num at hneg
      · nlinarith
    · nlinarith
  rw [det_fin_two, det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero, add_zero, h01]
  refine ⟨?_, ?_, hd⟩ <;> nlinarith [mul_nonneg hκ a, mul_nonneg hκ b]

section

variable {M : Site → Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ i j, Summable fun z => |M z i j|)
  (hs : ∀ z, (M z)ᵀ = M z) (he : ∀ z, M (-z) = M z)
  (h0 : ∀ k (x : Fin 2 → ℝ), 0 ≤ x ⬝ᵥ symb M k *ᵥ x)

/-- The inverse of the shifted symbol. -/
noncomputable def invS (M : Site → Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ) (k : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := (symb M k + κ • 1)⁻¹

include hM hs h0

lemma invS_apply {κ : ℝ} (hκ : 0 < κ) (k : ℝ × ℝ) (i j : Fin 2) :
    invS M κ k i j = (symb M k + κ • 1).adjugate i j / (symb M k + κ • 1).det := by
  have h1 := (det_shift_ge (symb_symm hs k) (h0 k) hκ.le).1
  have h2 : (symb M k + κ • 1).det ≠ 0 := (lt_of_lt_of_le (by positivity) h1).ne'
  rw [invS, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  field_simp

lemma continuous_shift (κ : ℝ) (i j : Fin 2) :
    Continuous fun k => (symb M k + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j := by
  simp only [Matrix.add_apply]
  exact (continuous_symb hM i j).add continuous_const

lemma continuous_det_shift (κ : ℝ) :
    Continuous fun k => (symb M k + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by
  simp_rw [det_fin_two]
  exact ((continuous_shift hM hs h0 κ 0 0).mul (continuous_shift hM hs h0 κ 1 1)).sub
    ((continuous_shift hM hs h0 κ 0 1).mul (continuous_shift hM hs h0 κ 1 0))

lemma continuous_invS {κ : ℝ} (hκ : 0 < κ) (i j : Fin 2) : Continuous fun k => invS M κ k i j := by
  simp_rw [invS_apply hM hs h0 hκ]
  refine Continuous.div ?_ (continuous_det_shift hM hs h0 κ) fun k => ?_
  · have hc := continuous_shift hM hs h0 κ
    simp_rw [adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
    · exact hc 1 1
    · exact (hc 0 1).neg
    · exact (hc 1 0).neg
    · exact hc 0 0
  · have h1 := (det_shift_ge (symb_symm hs k) (h0 k) hκ.le).1
    exact (lt_of_lt_of_le (by positivity) h1).ne'

lemma exists_entry_bound : ∃ C : ℝ, 0 < C ∧ ∀ k i j, |symb M k i j| ≤ C := by
  refine ⟨∑ i, ∑ j, ∑' z, |M z i j| + 1, by
    have : 0 ≤ ∑ i, ∑ j, ∑' z, |M z i j| := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      tsum_nonneg fun z => abs_nonneg _
    linarith, fun k i j => (abs_symb_le hM i j k).trans ?_⟩
  have h1 : ∑' z, |M z i j| ≤ ∑ j, ∑' z, |M z i j| :=
    Finset.single_le_sum (f := fun j => ∑' z, |M z i j|) (fun j _ => tsum_nonneg fun z => abs_nonneg _)
      (Finset.mem_univ j)
  have h2 : ∑ j, ∑' z, |M z i j| ≤ ∑ i, ∑ j, ∑' z, |M z i j| :=
    Finset.single_le_sum (f := fun i => ∑ j, ∑' z, |M z i j|)
      (fun i _ => Finset.sum_nonneg fun j _ => tsum_nonneg fun z => abs_nonneg _) (Finset.mem_univ i)
  linarith

lemma invS_bound {κ : ℝ} (hκ : 0 < κ) : ∃ C : ℝ, ∀ k i j, |invS M κ k i j| ≤ C := by
  obtain ⟨C, hC, hb⟩ := exists_entry_bound hM hs h0
  refine ⟨(C + κ) / κ ^ 2, fun k i j => ?_⟩
  have h1 := (det_shift_ge (symb_symm hs k) (h0 k) hκ.le).1
  have h2 : ∀ i j, |(symb M k + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j| ≤ C + κ := fun i j => by
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans (add_le_add (hb k i j) ?_)
    split_ifs
    · rw [mul_one, abs_of_pos hκ]
    · rw [mul_zero, abs_zero]; exact hκ.le
  rw [invS_apply hM hs h0 hκ, abs_div, abs_of_pos (lt_of_lt_of_le (by positivity) h1)]
  refine div_le_div₀ (by positivity) ?_ (by positivity) h1
  rw [adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, abs_neg]
  · exact h2 1 1
  · exact h2 0 1
  · exact h2 1 0
  · exact h2 0 0

lemma shift_posDef {κ : ℝ} (hκ : 0 < κ) (k : ℝ × ℝ) : (symb M k + κ • 1).PosDef := by
  refine posDef_of ?_ fun x hx => ?_
  · rw [transpose_add, symb_symm hs, transpose_smul, transpose_one]
  · rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    have h1 : 0 < x ⬝ᵥ x := by
      rw [← star_trivial x]
      simpa using dotProduct_star_self_pos_iff.mpr hx
    have := h0 k x
    positivity

/-- Lower bound for the inverse. -/
lemma invS_lower {κ : ℝ} (hκ : 0 < κ) : ∃ c : ℝ, 0 < c ∧ ∀ k (x : Fin 2 → ℝ),
    c * (x ⬝ᵥ x) ≤ x ⬝ᵥ invS M κ k *ᵥ x := by
  obtain ⟨C, hC, hb⟩ := exists_entry_bound hM hs h0
  set Λ := 2 * C + κ with hΛ
  have hΛ0 : 0 < Λ := by positivity
  refine ⟨Λ⁻¹, by positivity, fun k x => ?_⟩
  set P := symb M k + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ) with hP
  have hPp : P.PosDef := shift_posDef hM hs h0 hκ k
  have hPs := PosDef_symm hPp
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hPp.det_pos.ne'
  set y := P⁻¹ *ᵥ x with hy
  have h1 : P *ᵥ y = x := by rw [hy, mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec]
  have h2 : x ⬝ᵥ P *ᵥ x ≤ Λ * (x ⬝ᵥ x) := by
    rw [hP, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    have := quad_le_of_entries (hb k) x
    rw [hΛ]; linarith
  have h3 : 0 ≤ (y - Λ⁻¹ • x) ⬝ᵥ P *ᵥ (y - Λ⁻¹ • x) := by
    have := hPp.posSemidef.dotProduct_mulVec_nonneg (y - Λ⁻¹ • x)
    rwa [star_trivial] at this
  have h4 : y ⬝ᵥ P *ᵥ x = x ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPs, h1]
  rw [mulVec_sub, h1, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, h4, dotProduct_comm y x] at h3
  simp only [smul_eq_mul] at h3
  have h5 : Λ⁻¹ * (Λ⁻¹ * (x ⬝ᵥ P *ᵥ x)) ≤ Λ⁻¹ * (x ⬝ᵥ x) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [inv_mul_le_iff₀ hΛ0]; exact h2
  change Λ⁻¹ * (x ⬝ᵥ x) ≤ x ⬝ᵥ y
  linarith

/-- The limit `κ → 0`. -/
lemma exists_kappa (hint : Integrable (fun k => log (symb M k).det) μ₂)
    (hpos : ∀ᵐ k ∂μ₂, 0 < (symb M k).det) {ε : ℝ} (hε : 0 < ε) : ∃ κ : ℝ, 0 < κ ∧
      Integrable (fun k => log (symb M k + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det) μ₂ ∧
      ∫ k, log (symb M k + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ∂μ₂ ≤
        ∫ k, log (symb M k).det ∂μ₂ + ε := by
  obtain ⟨C, hC, hb⟩ := exists_entry_bound hM hs h0
  set B := 2 * (C + 1) ^ 2 + 1 with hB
  have hdet : ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 → ∀ k,
      (symb M k + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≤ B := fun κ h1 h2 k => by
    have h3 : ∀ i j, |(symb M k + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j| ≤ C + 1 := fun i j => by
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      refine (abs_add_le _ _).trans (add_le_add (hb k i j) ?_)
      split_ifs
      · rw [mul_one, abs_of_nonneg h1]; exact h2
      · rw [mul_zero, abs_zero]; norm_num
    rw [det_fin_two]
    refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
    rw [abs_mul, abs_mul]
    have h4 := mul_le_mul (h3 0 0) (h3 1 1) (abs_nonneg _) (by positivity)
    have h5 := mul_le_mul (h3 0 1) (h3 1 0) (abs_nonneg _) (by positivity)
    rw [hB]; nlinarith
  have hB1 : 0 ≤ log B := log_nonneg (by rw [hB]; nlinarith [sq_nonneg (C + 1)])
  have hbd : ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 → ∀ᵐ k ∂μ₂,
      ‖log (symb M k + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det‖ ≤ |log (symb M k).det| + log B := by
    intro κ h1 h2
    filter_upwards [hpos] with k hk
    have h3 := (det_shift_ge (symb_symm hs k) (h0 k) h1).2.1
    have h4 := log_le_log hk h3
    have h5 := log_le_log (hk.trans_le h3) (hdet κ h1 h2 k)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le (log (symb M k).det)]
    · linarith [abs_nonneg (log (symb M k).det)]
  have hm : ∀ κ : ℝ, AEStronglyMeasurable
      (fun k => log (symb M k + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det) μ₂ := fun κ =>
    (measurable_log.comp (continuous_det_shift hM hs h0 κ).measurable).aestronglyMeasurable
  have hi : ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 →
      Integrable (fun k => log (symb M k + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det) μ₂ :=
    fun κ h1 h2 => (hint.abs.add (integrable_const _)).mono' (hm κ) (hbd κ h1 h2)
  have ht : Tendsto (fun κ : ℝ => ∫ k, log (symb M k + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ∂μ₂)
      (𝓝[>] 0) (𝓝 (∫ k, log (symb M k).det ∂μ₂)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun k => |log (symb M k).det| + log B)
      (Eventually.of_forall hm) ?_ (hint.abs.add (integrable_const _)) ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds (one_pos (α := ℝ)))]
        with κ h1 h2
      exact hbd κ (le_of_lt h1) h2
    · filter_upwards [hpos] with k hk
      have h1 : Continuous fun κ : ℝ => (symb M k + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by
        simp_rw [det_fin_two, Matrix.add_apply, Matrix.smul_apply]
        fun_prop
      have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rw [zero_smul, add_zero] at h2
      exact h2.log hk.ne'
  have h1 := ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  obtain ⟨κ, h2, h3, h4⟩ := (h1.and (by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds (one_pos (α := ℝ)))]
      with κ h1 h2
    exact (⟨h1, h2⟩ : 0 < κ ∧ κ ≤ 1))).exists
  exact ⟨κ, h3, hi κ h3.le h4, h2.le⟩

include he

/-- The upper bound in Szegő's theorem. -/
theorem szego_upper (hint : Integrable (fun k => log (symb M k).det) μ₂)
    (hpos : ∀ᵐ k ∂μ₂, 0 < (symb M k).det) (hG : ∀ N, (tm M (box0 N)).PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, log (tm M (box0 N)).det ≤ (N : ℝ) ^ 2 * (∫ k, log (symb M k).det ∂μ₂ + ε) := by
  obtain ⟨κ, hκ, hi, hle⟩ := exists_kappa hM hs h0 hint hpos (half_pos hε)
  obtain ⟨C, hC⟩ := invS_bound hM hs h0 hκ
  obtain ⟨c, hc, hlow⟩ := invS_lower hM hs h0 hκ
  have hEi : ∀ i j, Integrable (fun k => invS M κ k i j) μ₂ := fun i j =>
    integrable_μ₂_of_continuous (continuous_invS hM hs h0 hκ i j) fun k => hC k i j
  have hEs : ∀ k, (invS M κ k)ᵀ = invS M κ k := fun k => by
    unfold invS
    rw [transpose_nonsing_inv, transpose_add, symb_symm hs, transpose_smul, transpose_one]
  have hSp : ∀ N, (tm (kr (invS M κ)) (box0 N)).PosDef := fun N => by
    refine posDef_of (tm_symm (kr_symm hEs) kr_even) fun x hx => ?_
    rw [quad_tm_kr hEi]
    have h1 : 0 < x ⬝ᵥ x := by
      rw [← star_trivial x]
      simpa using dotProduct_star_self_pos_iff.mpr hx
    have h2 : c * (x ⬝ᵥ x) ≤ ∫ k, ffm (invS M κ k) x k ∂μ₂ := by
      rw [← integral_ffn, ← integral_const_mul]
      refine integral_mono ((integrable_ffm (D := fun _ => 1) (fun i j => integrable_const _) x).const_mul c)
        (integrable_ffm hEi x) fun k => ?_
      dsimp only [ffn]
      rw [← ffm_smul]
      refine ffm_mono (fun y => ?_) x k
      rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
      exact hlow k y
    exact lt_of_lt_of_le (by positivity) h2
  have hEpos : ∀ k, (invS M κ k).PosDef := fun k => (shift_posDef hM hs h0 hκ k).inv
  have hdetE : ∀ k, log (invS M κ k).det = -log (symb M k + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det :=
    fun k => by
      unfold invS
      rw [det_nonsing_inv, Ring.inverse_eq_inv', log_inv]
  have hJ : ∀ N : ℕ, -((N : ℝ) ^ 2 * ∫ k, log (symb M k + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ∂μ₂) ≤
      log (tm (kr (invS M κ)) (box0 N)).det := fun N => by
    have h1 := jensen_det hEi (Eventually.of_forall hEpos)
      (by simp_rw [hdetE]; exact hi.neg) (box0 N) (hSp N)
    simp_rw [hdetE] at h1
    rw [integral_neg, card_box0] at h1
    push_cast at h1
    linarith
  -- the trace
  set F : Site → ℝ := fun z => ∑ i, ∑ j, M z i j * kr (invS M κ) z i j with hF
  have hFs : ∀ i j, HasSum (fun z => M z i j * kr (invS M κ) z i j)
      (∫ k, symb M k i j * invS M κ k i j ∂μ₂) := fun i j => integral_symb_mul hM i j (hEi i j)
  have hF1 : HasSum F (∑ i, ∑ j, ∫ k, symb M k i j * invS M κ k i j ∂μ₂) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ => hFs i j
  have hF2 : ∑' z, F z ≤ 2 := by
    rw [hF1.tsum_eq]
    have hii : ∀ i j, Integrable (fun k => symb M k i j * invS M κ k i j) μ₂ := fun i j =>
      (hEi i j).bdd_mul (c := ∑' z, |M z i j|) (continuous_symb hM i j).aestronglyMeasurable
        (Eventually.of_forall fun k => abs_symb_le hM i j k)
    have e : ∑ i, ∑ j, ∫ k, symb M k i j * invS M κ k i j ∂μ₂ =
        ∫ k, ∑ i, ∑ j, symb M k i j * invS M κ k i j ∂μ₂ := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hii i j]
      exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hii i j).symm
    rw [e]
    have h2 : ∫ _ : ℝ × ℝ, (2 : ℝ) ∂μ₂ = 2 := by simp
    rw [← h2]
    refine integral_mono (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hii i j)
      (integrable_const _) fun k => ?_
    dsimp only
    set P := symb M k + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ) with hP
    have hPp : P.PosDef := shift_posDef hM hs h0 hκ k
    have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hPp.det_pos.ne'
    have h3 : (symb M k * invS M κ k).trace = 2 - κ * (invS M κ k).trace := by
      have h4 : symb M k * invS M κ k = 1 - κ • invS M κ k := by
        have h5 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
        rw [show invS M κ k = P⁻¹ from rfl, eq_sub_iff_add_eq, ← h5, hP, add_mul, smul_mul_assoc,
          one_mul]
      rw [h4, trace_sub, trace_one, trace_smul, smul_eq_mul]; simp
    have h5 : (symb M k * invS M κ k).trace = ∑ i, ∑ j, symb M k i j * invS M κ k i j := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have := congrFun (congrFun (hEs k) i) j
      rw [Matrix.transpose_apply] at this
      rw [this]
    have h6 := (hEpos k).posSemidef.trace_nonneg
    rw [← h5, h3]
    nlinarith
  have htr : ∀ N, (tm M (box0 N) * tm (kr (invS M κ)) (box0 N)).trace =
      ∑ v ∈ box0 N, ∑ w ∈ box0 N, F (v - w) := fun N => by
    have hsy : (tm (kr (invS M κ)) (box0 N))ᵀ = tm (kr (invS M κ)) (box0 N) :=
      tm_symm (kr_symm hEs) kr_even
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, hF]
    rw [← Finset.sum_coe_sort (box0 N)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_coe_sort (box0 N)]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun hsy (v, i)) (w, j)
    rw [Matrix.transpose_apply] at this
    rw [this]; rfl
  have hlim := (fejer hF1.summable).eventually (gt_mem_nhds (lt_of_le_of_lt hF2
    (lt_add_of_pos_right 2 (half_pos hε))))
  filter_upwards [hlim, eventually_gt_atTop 0] with N hN hN0
  have hN1 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  rw [div_lt_iff₀ hN1, ← htr] at hN
  have h1 := log_det_add_log_det_le (hG N) (hSp N)
  have h2 : (Fintype.card (box0 N × Fin 2) : ℝ) = 2 * (N : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_coe, card_box0, Fintype.card_fin]; push_cast; ring
  rw [h2] at h1
  have h3 := hJ N
  have h4 := mul_le_mul_of_nonneg_left hle hN1.le
  nlinarith

end

end LJ.Low
