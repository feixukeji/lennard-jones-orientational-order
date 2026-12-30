import LJ.Num.HJet

/-! Bounds for the Taylor remainder of `H` and for the effect of the correction `Δ`. -/

open Complex
open scoped Real

namespace LJCheck

open OAI.SharpPlanar (b b_pos h h_pos B B_pos Node X CardinalData Pmoment basisMoment
  cardinalSeries K densityBound kernelEnvelope positiveData)

attribute [local irreducible] mkA6 kappaR zetaR

/-! ### Exponential sequences -/

lemma mem_expSeq {e0 g : RB} {x y : ℝ} (h0 : e0.Mem x) (hg : g.Mem y) {j : ℕ} (hj : j ≤ 23) :
    (aget (expSeq e0 g) j).Mem (x * y ^ j / (j.factorial : ℝ)) := by
  unfold expSeq
  rw [aget_iterArr _ _ hj]
  clear hj
  induction j with
  | zero => simpa [iterFn] using h0
  | succ j ih =>
    rw [iterFn]
    have h := RB.mem_divNat (k := j + 1) (Nat.succ_pos j) (RB.mem_mul ih hg)
    have e : x * y ^ (j + 1) / ((j + 1).factorial : ℝ) =
        x * y ^ j / (j.factorial : ℝ) * y / ((j + 1 : ℕ) : ℝ) := by
      have h1 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
      have h2 : ((j : ℝ) + 1) ≠ 0 := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast
      field_simp
    rw [e]; exact h

lemma abs_le_hi {a : RB} {x y : ℝ} (ha : a.Mem x) (h : |y| ≤ x) : |y| * 2 ^ 80 ≤ (a.hi : ℝ) :=
  (mul_le_mul_of_nonneg_right h (by positivity)).trans (RB.le_hi ha)

lemma mem_ofFrac_nat (p q : ℕ) (hq : 0 < q) : (RB.ofFrac (p : ℤ) q).Mem ((p : ℝ) / q) := by
  have := RB.mem_ofFrac (p : ℤ) hq
  simpa only [Int.cast_natCast] using this

lemma mem_frac8192 (n : ℕ) : (RB.ofFrac (n : ℤ) 8192).Mem ((n : ℝ) / 8192) := by
  have := mem_ofFrac_nat n 8192 (by norm_num)
  simpa only [Nat.cast_ofNat] using this

lemma mem_delta0 : delta0.Mem (1 / 10 ^ 7) := by
  have := RB.mem_ofFrac 1 (q := 10000000) (by norm_num)
  norm_num [delta0] at this ⊢
  exact this

lemma mem_kenvR : kenvR.Mem (1877 / 10000) := by
  have := RB.mem_ofFrac 1877 (q := 10000) (by norm_num)
  simpa [kenvR] using this

lemma mem_c1173 : c1173.Mem (1173 / 100) := by
  have := RB.mem_ofFrac 1173 (q := 100) (by norm_num)
  simpa [c1173] using this

lemma mem_c29 : c29.Mem (29 / 10) := by
  have := RB.mem_ofFrac 29 (q := 10) (by norm_num)
  simpa [c29] using this

/-! ### Library bounds in numerical form -/

lemma densityBound_le : densityBound ≤ 198 := by
  unfold densityBound
  have h := Real.pi_lt_d4
  have h0 := Real.pi_pos
  nlinarith

lemma kernelEnvelope_le (k : ℕ) {s t : ℝ} (hst : t ≤ s) :
    kernelEnvelope k s ≤ 29 / 10 * (1173 / 100) ^ k * Real.exp (-(1877 / 10000) * t) ∨
      t < 0 := by
  rcases lt_or_ge t 0 with ht | ht
  · exact Or.inr ht
  refine Or.inl ?_
  have hb : (866 : ℝ) / 1000 ≤ b := by
    have h1 := OAI.SharpPlanar.b_sq
    have h2 := b_pos
    nlinarith
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_d4
  have hπ3 := Real.pi_gt_d4
  have h1 : 1 / (b * h) ≤ 29 / 10 := by
    have hh : h = 2 / 5 := rfl
    rw [hh, div_le_iff₀ (by positivity)]
    nlinarith
  have h2 : π * (B / h + h) ≤ 1173 / 100 := by
    have e : B / h + h = 56 / 15 := by norm_num [OAI.SharpPlanar.B, OAI.SharpPlanar.h]
    rw [e]; linarith
  have h3 : 0 ≤ π * (B / h + h) := by
    have := h_pos; have := B_pos; positivity
  have h4 : Real.exp (-OAI.SharpPlanar.kappa * s) ≤ Real.exp (-(1877 / 10000) * t) := by
    refine Real.exp_le_exp.mpr ?_
    have hk : (1877 : ℝ) / 10000 ≤ OAI.SharpPlanar.kappa := by
      unfold OAI.SharpPlanar.kappa; linarith
    have := mul_le_mul hk hst ht (by linarith : (0 : ℝ) ≤ OAI.SharpPlanar.kappa)
    linarith
  unfold kernelEnvelope
  exact mul_le_mul (mul_le_mul h1 (pow_le_pow_left₀ h3 h2 k) (pow_nonneg h3 k) (by norm_num))
    h4 (Real.exp_pos _).le (by positivity)

lemma abs_cardinalSeries_le (p : CardinalData) (k : ℕ) (s : ℝ) :
    |cardinalSeries p k s| ≤
      (25 * |p.C| + densityBound * (|p.c₀| + |p.d₀| + ‖p.x‖)) * π ^ k := by
  unfold cardinalSeries
  have hd := OAI.SharpPlanar.densityBound_nonneg
  have hsum := OAI.SharpPlanar.cardinalSeries_summable p k s
  have hmaj := (OAI.SharpPlanar.X_summable_pairs p.x).mul_left (densityBound * π ^ k)
  have ht : |∑' n : Node, (p.x (n, false) * basisMoment false n.val k s +
      p.x (n, true) * basisMoment true n.val k s)| ≤ densityBound * π ^ k * ‖p.x‖ := by
    rw [← Real.norm_eq_abs, OAI.SharpPlanar.X_norm, ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hsum.norm).trans
      (hsum.norm.tsum_le_tsum (OAI.SharpPlanar.cardinalSeries_summand_bound p k s) hmaj)
  have h0 : |p.C * Pmoment k s| ≤ |p.C| * (25 * π ^ k) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (LJ.abs_Pmoment_le k s) (abs_nonneg _)
  have h1 : |p.c₀ * basisMoment false 0 k s| ≤ |p.c₀| * (densityBound * π ^ k) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (OAI.SharpPlanar.basisMoment_bound _ _ _ _) (abs_nonneg _)
  have h2 : |p.d₀ * basisMoment true 0 k s| ≤ |p.d₀| * (densityBound * π ^ k) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (OAI.SharpPlanar.basisMoment_bound _ _ _ _) (abs_nonneg _)
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add h0 h1)) h2)) ht).trans (le_of_eq ?_)
  ring

/-! ### The norm of the reference list -/

noncomputable def nref (co : Coef) : ℝ :=
  ∑ k ∈ Finset.range 138,
    (|(co.c.getD (k + 1) 0 : ℝ) / 2 ^ 80| + |(co.d.getD (k + 1) 0 : ℝ) / 2 ^ 80|)

lemma nref_nonneg (co : Coef) : 0 ≤ nref co :=
  Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma norm_xref_le (co : Coef) : ‖xref co‖ ≤ nref co := by
  unfold xref nref
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [lp.norm_single (by norm_num : (0 : ENNReal) < 1),
    lp.norm_single (by norm_num : (0 : ENNReal) < 1), Real.norm_eq_abs, Real.norm_eq_abs]

lemma nref_eq (co : Coef) : nref co = ((normRef co).mid : ℝ) / 2 ^ 80 := by
  unfold nref normRef
  dsimp only
  rw [sumInt_eq, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80), Int.cast_add,
    Int.cast_natCast, Int.cast_natCast, RB.abs_natAbs_cast, RB.abs_natAbs_cast]
  ring

lemma mem_normRef (co : Coef) : (normRef co).Mem (nref co) := by
  rw [nref_eq]
  unfold RB.Mem
  rw [div_mul_cancel₀ _ (by positivity)]
  have : (normRef co).rad = 0 := rfl
  simp [this]

lemma normOk_of_check {p : CardinalData} {co : Coef} (h : checkNorm co = true)
    (he : |p.c₀| + |p.d₀| ≤ 10) : NormOk p co ∧ nref co ≤ 20 := by
  unfold checkNorm at h
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h
  obtain ⟨hw, hn⟩ := h
  have hn' : nref co ≤ 20 := by
    rw [nref_eq, div_le_iff₀ (by positivity)]
    have : (((normRef co).mid : ℤ) : ℝ) ≤ ((20 * unit : ℤ) : ℝ) := by exact_mod_cast hn
    push_cast [unit_cast] at this
    exact this
  have hsplit : ∀ w : ℕ → ℝ,
      ∑ n ∈ Finset.range 139, (|cR p n co| + |dR' p n co|) * w (n0Nat n) =
      (|p.c₀| + |p.d₀|) * w 0 + ∑ k ∈ Finset.range 138,
        (|(co.c.getD (k + 1) 0 : ℝ) / 2 ^ 80| + |(co.d.getD (k + 1) 0 : ℝ) / 2 ^ 80|) *
          w (nodeNat k) := by
    intro w
    rw [Finset.sum_range_succ' _ 138, add_comm]
    congr 1
  refine ⟨⟨?_, ?_⟩, hn'⟩
  · have := hsplit (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    unfold nref at hn'
    linarith
  · rw [hsplit (fun n => (2 : ℝ) ^ ((756 * n + 999) / 1000))]
    have e0 : (756 * 0 + 999) / 1000 = 0 := by norm_num
    rw [e0, pow_zero, mul_one]
    have hsum : ∑ k ∈ Finset.range 138,
        (|(co.c.getD (k + 1) 0 : ℝ) / 2 ^ 80| + |(co.d.getD (k + 1) 0 : ℝ) / 2 ^ 80|) *
          2 ^ ((756 * nodeNat k + 999) / 1000) = (expNorm co : ℝ) / 2 ^ 80 := by
      unfold expNorm
      rw [sumInt_eq, Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80), Int.cast_mul,
        Int.cast_add, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, RB.abs_natAbs_cast,
        RB.abs_natAbs_cast, Nat.cast_pow, Nat.cast_ofNat]
      ring
    have hw' : (expNorm co : ℝ) / 2 ^ 80 ≤ 2 ^ 150 := by
      rw [div_le_iff₀ (by positivity)]
      refine (Int.cast_le.mpr hw).trans_eq ?_
      rw [Int.cast_pow, Int.cast_ofNat, ← pow_add]
    rw [hsum]
    have h10 : (10 : ℝ) ≤ 2 ^ 150 := by
      refine le_trans (by norm_num : (10 : ℝ) ≤ 2 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have e1 : (2 : ℝ) ^ 151 = 2 ^ 150 + 2 ^ 150 := by rw [pow_succ]; ring
    rw [e1]
    exact add_le_add (he.trans h10) hw'

/-! ### `bigV` -/

/-- The value enclosed by `bigV`. -/
noncomputable def Vval (p : CardinalData) (co : Coef) : ℝ :=
  25 * |p.C| + 198 * (|p.c₀| + |p.d₀| + nref co + 1 / 10 ^ 7)

lemma mem_bigV {L : ListD} {p : CardinalData} (r : Rep L p) : (bigV L).Mem (Vval p L.co) := by
  have h1 := RB.mem_mulInt 25 (mem_absB r.C)
  have h2 := RB.mem_mulInt 198 (RB.mem_add (RB.mem_add (RB.mem_add (mem_absB r.c0)
    (mem_absB r.d0)) (mem_normRef L.co)) mem_delta0)
  have h := RB.mem_add h1 h2
  unfold Vval
  have e : ((25 : ℤ) : ℝ) = 25 := by norm_num
  have e' : ((198 : ℤ) : ℝ) = 198 := by norm_num
  rw [e, e'] at h
  exact h

lemma norm_le_of_close {x : X} {co : Coef} (hx : ‖x - xref co‖ ≤ 1 / 10 ^ 7) :
    ‖x‖ ≤ nref co + 1 / 10 ^ 7 := by
  have h := norm_le_norm_add_norm_sub' x (xref co)
  exact h.trans (add_le_add (norm_xref_le co) hx)

lemma Vbound {p : CardinalData} {co : Coef} (hx : ‖p.x - xref co‖ ≤ 1 / 10 ^ 7) :
    25 * |p.C| + densityBound * (|p.c₀| + |p.d₀| + ‖p.x‖) ≤ Vval p co := by
  unfold Vval
  have h1 := norm_le_of_close hx
  have h2 : 0 ≤ |p.c₀| + |p.d₀| + ‖p.x‖ := by positivity
  have h3 := mul_le_mul densityBound_le
    (show |p.c₀| + |p.d₀| + ‖p.x‖ ≤ |p.c₀| + |p.d₀| + nref co + 1 / 10 ^ 7 by linarith)
    h2 (by norm_num)
  linarith

/-! ### The correction and the remainder -/

lemma abs_cardinalSeries_positive (e : X) (k : ℕ) (s : ℝ) (he : ‖e‖ ≤ 1 / 10 ^ 7) :
    |cardinalSeries (positiveData e) k s| ≤ 198 * (1 / 10 ^ 7) * π ^ k := by
  have h := abs_cardinalSeries_le (positiveData e) k s
  have e1 : 25 * |(positiveData e).C| + densityBound *
      (|(positiveData e).c₀| + |(positiveData e).d₀| + ‖(positiveData e).x‖) =
      densityBound * ‖e‖ := by simp [positiveData]
  rw [e1] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact mul_le_mul densityBound_le he (norm_nonneg _) (by norm_num)

lemma abs_K_positive (e : X) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) (he : ‖e‖ ≤ 1 / 10 ^ 7) :
    |K (positiveData e) k s| ≤
      198 * (1 / 10 ^ 7) * (29 / 10 * (1173 / 100) ^ k * Real.exp (-(1877 / 10000) * s)) := by
  have h := OAI.SharpPlanar.K_positive_bound e k hs
  rcases kernelEnvelope_le k (le_refl s) with h' | h'
  · refine h.trans (mul_le_mul ?_ h' (OAI.SharpPlanar.kernelEnvelope_nonneg _ _) (by norm_num))
    exact mul_le_mul densityBound_le he (norm_nonneg _) (by norm_num)
  · exact absurd h' (not_lt.mpr hs)

lemma hErr_bound {cn rn K' k : ℕ} (hk : k < K') (hK : K' ≤ 24) {e1 e2 : X}
    (h1 : ‖e1‖ ≤ 1 / 10 ^ 7) (h2 : ‖e2‖ ≤ 1 / 10 ^ 7) :
    |(cardinalSeries (positiveData e1) k ((cn : ℝ) / 8192) +
        K (positiveData e2) k ((cn : ℝ) / 8192)) * ((rn : ℝ) / 8192) ^ k / (k.factorial : ℝ)| *
      2 ^ 80 ≤ ((aget (hErr cn rn K') k : ℤ) : ℝ) := by
  set c : ℝ := (cn : ℝ) / 8192 with hc
  set ρ : ℝ := (rn : ℝ) / 8192 with hρ
  have hc0 : 0 ≤ c := by positivity
  have hρ0 : 0 ≤ ρ := by positivity
  have hρm : (RB.ofFrac (rn : ℤ) 8192).Mem ρ := mem_frac8192 rn
  have hcm : (RB.ofFrac (cn : ℤ) 8192).Mem c := mem_frac8192 cn
  have he : (rbexp (-(kenvR * RB.ofFrac (cn : ℤ) 8192))).Mem
      (Real.exp (-(1877 / 10000 * c))) := mem_rbexp (RB.mem_neg (RB.mem_mul mem_kenvR hcm))
  have hk' : k ≤ 23 := by omega
  have ha := mem_expSeq (RB.mem_ofInt 1) (RB.mem_mul mem_piR hρm) hk'
  have hb := mem_expSeq (RB.mem_ofInt 1) (RB.mem_mul mem_c1173 hρm) hk'
  have hmem := RB.mem_mul (RB.mem_mulInt 198 mem_delta0)
    (RB.mem_add ha (RB.mem_mul (RB.mem_mul mem_c29 hb) he))
  unfold hErr
  dsimp only
  rw [aget_memo _ hk]
  refine abs_le_hi hmem ?_
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hA := abs_cardinalSeries_positive e1 k c h1
  have hB := abs_K_positive e2 k hc0 h2
  rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hρ0 k), abs_of_pos hfac]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add hA hB)) (pow_nonneg hρ0 k)) hfac.le).trans (le_of_eq ?_)
  have e3 : -(1877 / 10000 : ℝ) * c = -(1877 / 10000 * c) := by ring
  rw [e3, mul_pow π ρ, mul_pow (1173 / 100 : ℝ) ρ]
  push_cast
  ring

lemma hRem_bound {L₁ L₂ : ListD} {p₁ p₂ : CardinalData} (m₁ : (bigV L₁).Mem (Vval p₁ L₁.co))
    (m₂ : (bigV L₂).Mem (Vval p₂ L₂.co))
    (x₁ : ‖p₁.x - xref L₁.co‖ ≤ 1 / 10 ^ 7) (x₂ : ‖p₂.x - xref L₂.co‖ ≤ 1 / 10 ^ 7)
    {cn rn K' : ℕ} (hK : K' ≤ 23) (hrc : rn ≤ cn) {s : ℝ}
    (hs : ((cn - rn : ℕ) : ℝ) / 8192 ≤ s) :
    |Hex p₁ p₂ K' s ((rn : ℝ) / 8192)| * 2 ^ 80 ≤
      (hRem (bigV L₁) (bigV L₂) cn rn K' : ℝ) := by
  set ρ : ℝ := (rn : ℝ) / 8192 with hρ
  set t : ℝ := ((cn - rn : ℕ) : ℝ) / 8192 with ht
  have hρ0 : 0 ≤ ρ := by positivity
  have ht0 : 0 ≤ t := by positivity
  have hs0 : 0 ≤ s := ht0.trans hs
  have hρm : (RB.ofFrac (rn : ℤ) 8192).Mem ρ := mem_frac8192 rn
  have htm : (RB.ofFrac ((cn - rn : ℕ) : ℤ) 8192).Mem t := mem_frac8192 (cn - rn)
  have he : (rbexp (-(kenvR * RB.ofFrac ((cn - rn : ℕ) : ℤ) 8192))).Mem
      (Real.exp (-(1877 / 10000 * t))) := mem_rbexp (RB.mem_neg (RB.mem_mul mem_kenvR htm))
  have ha := mem_expSeq (RB.mem_ofInt 1) (RB.mem_mul mem_piR hρm) hK
  have hb := mem_expSeq (RB.mem_ofInt 1) (RB.mem_mul mem_c1173 hρm) hK
  have hmem := RB.mem_add (RB.mem_mul m₁ ha)
    (RB.mem_mul (RB.mem_mul (RB.mem_mul m₂ mem_c29) hb) he)
  unfold hRem
  dsimp only
  refine abs_le_hi hmem ?_
  have hfac : (0 : ℝ) < (K'.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos K'
  have hV1 := Vbound x₁
  have hV2 := Vbound x₂
  have hd := OAI.SharpPlanar.densityBound_nonneg
  have hA : |cardinalSeries p₁ K' s| ≤ Vval p₁ L₁.co * π ^ K' :=
    (abs_cardinalSeries_le p₁ K' s).trans
      (mul_le_mul_of_nonneg_right hV1 (by positivity))
  have hV20 : 0 ≤ 25 * |p₂.C| + densityBound * (|p₂.c₀| + |p₂.d₀| + ‖p₂.x‖) := by positivity
  have hB : |K p₂ K' s| ≤ Vval p₂ L₂.co *
      (29 / 10 * (1173 / 100) ^ K' * Real.exp (-(1877 / 10000) * t)) := by
    have h := OAI.SharpPlanar.K_bound p₂ K' hs0
    rcases kernelEnvelope_le K' hs with h' | h'
    · exact h.trans (mul_le_mul hV2 h' (OAI.SharpPlanar.kernelEnvelope_nonneg _ _)
        (hV20.trans hV2))
    · exact absurd h' (not_lt.mpr ht0)
  unfold Hex
  rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hρ0 K'), abs_of_pos hfac]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add hA hB)) (pow_nonneg hρ0 K')) hfac.le).trans (le_of_eq ?_)
  have e3 : -(1877 / 10000 : ℝ) * t = -(1877 / 10000 * t) := by ring
  rw [e3, mul_pow π ρ, mul_pow (1173 / 100 : ℝ) ρ]
  push_cast
  ring

end LJCheck
