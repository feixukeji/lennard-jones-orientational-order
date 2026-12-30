import LJ.Num.TauTM
import LJ.Num.Cells

/-! Soundness of the jets of the fundamental solutions (one-parameter family of profiles). -/

open Complex
open scoped Real

namespace LJCheck

open OAI.SharpPlanar (Node X CardinalData cardinalSeries K positiveData densityBound)

attribute [local irreducible] mkA6 kappaR zetaR memo mkCtx

/-! ### Uniform bound for the functions `HJ` of small lists -/

/-- `198 (π^k + 2.9 · 11.73^k e^{-0.1877 c}) ρ^k / k!`. -/
noncomputable def hU (k : ℕ) (c ρ : ℝ) : ℝ :=
  198 * ((π * ρ) ^ k / (k.factorial : ℝ) +
    29 / 10 * ((1173 / 100 * ρ) ^ k / (k.factorial : ℝ)) * Real.exp (-(1877 / 10000 * c)))

lemma hU_nonneg (k : ℕ) (c : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ hU k c ρ := by
  unfold hU; positivity

lemma hU_antitone (k : ℕ) {c s ρ : ℝ} (hρ : 0 ≤ ρ) (h : c ≤ s) : hU k s ρ ≤ hU k c ρ := by
  unfold hU
  have h1 : Real.exp (-(1877 / 10000 * s)) ≤ Real.exp (-(1877 / 10000 * c)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2 : 0 ≤ 29 / 10 * ((1173 / 100 * ρ) ^ k / (k.factorial : ℝ)) := by positivity
  have h3 := mul_le_mul_of_nonneg_left h1 h2
  linarith

lemma mem_hUnit {cn rn K' k : ℕ} (hk : k < K') (hK : K' ≤ 24) :
    (aget (hUnit cn rn K') k).Mem (hU k ((cn : ℝ) / 8192) ((rn : ℝ) / 8192)) := by
  have hρm : (RB.ofFrac (rn : ℤ) 8192).Mem ((rn : ℝ) / 8192) := mem_frac8192 rn
  have hcm : (RB.ofFrac (cn : ℤ) 8192).Mem ((cn : ℝ) / 8192) := mem_frac8192 cn
  have he := mem_rbexp (RB.mem_neg (RB.mem_mul mem_kenvR hcm))
  have hk' : k ≤ 23 := by omega
  have ha := mem_expSeq (RB.mem_ofInt 1) (RB.mem_mul mem_piR hρm) hk'
  have hb := mem_expSeq (RB.mem_ofInt 1) (RB.mem_mul mem_c1173 hρm) hk'
  have h := RB.mem_mulInt 198 (RB.mem_add ha (RB.mem_mul (RB.mem_mul mem_c29 hb) he))
  unfold hUnit
  dsimp only
  rw [aget_memo _ hk]
  have e : hU k ((cn : ℝ) / 8192) ((rn : ℝ) / 8192) = ((198 : ℤ) : ℝ) *
      (((1 : ℤ) : ℝ) * (π * ((rn : ℝ) / 8192)) ^ k / (k.factorial : ℝ) +
        29 / 10 * (((1 : ℤ) : ℝ) * (1173 / 100 * ((rn : ℝ) / 8192)) ^ k / (k.factorial : ℝ)) *
          Real.exp (-(1877 / 10000 * ((cn : ℝ) / 8192)))) := by
    unfold hU; push_cast; ring
  rw [e]
  exact h

/-- `HJ` of a pair of lists without extra data. -/
lemma HJ_positive_bound {e1 e2 : X} {η : ℝ} (h1 : ‖e1‖ ≤ η) (h2 : ‖e2‖ ≤ η) (k : ℕ) {s ρ : ℝ}
    (hs : 0 ≤ s) (hρ : 0 ≤ ρ) :
    |HJ (positiveData e1) (positiveData e2) k s * ρ ^ k| ≤ η * hU k s ρ := by
  have hη : 0 ≤ η := (norm_nonneg _).trans h1
  have hA : |cardinalSeries (positiveData e1) k s| ≤ 198 * η * π ^ k := by
    have h := abs_cardinalSeries_le (positiveData e1) k s
    have e : 25 * |(positiveData e1).C| + densityBound *
        (|(positiveData e1).c₀| + |(positiveData e1).d₀| + ‖(positiveData e1).x‖) =
        densityBound * ‖e1‖ := by simp [positiveData]
    rw [e] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul densityBound_le h1 (norm_nonneg _) (by norm_num)
  have hB : |K (positiveData e2) k s| ≤
      198 * η * (29 / 10 * (1173 / 100) ^ k * Real.exp (-(1877 / 10000) * s)) := by
    have h := OAI.SharpPlanar.K_positive_bound e2 k hs
    rcases kernelEnvelope_le k (le_refl s) with h' | h'
    · refine h.trans (mul_le_mul ?_ h' (OAI.SharpPlanar.kernelEnvelope_nonneg _ _) (by positivity))
      exact mul_le_mul densityBound_le h2 (norm_nonneg _) (by norm_num)
    · exact absurd h' (not_lt.mpr hs)
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  unfold HJ Hex
  rw [one_pow, mul_one, abs_mul, abs_div, abs_of_nonneg (pow_nonneg hρ k), abs_of_pos hfac]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add hA hB)) hfac.le) (pow_nonneg hρ k)).trans (le_of_eq ?_)
  unfold hU
  have e3 : -(1877 / 10000 : ℝ) * s = -(1877 / 10000 * s) := by ring
  rw [e3, mul_pow π ρ, mul_pow (1173 / 100 : ℝ) ρ]
  ring

/-! ### The fundamental solutions -/

/-- `1` if `b = j`. -/
noncomputable def ind (b j : ℕ) : ℝ := if b = j then 1 else 0

lemma mem_isB (b j : ℕ) : (isB b j).Mem (ind b j) := by
  unfold isB ind
  split
  · simpa using RB.mem_ofInt 1
  · exact RB.mem_zero

/-- First list of the pair number `f < 30`. -/
noncomputable def fundP (x : ℕ → X × X) (f : ℕ) : CardinalData :=
  if f < 15 then ⟨ind f 2, ind f 0, ind f 1, (x f).1⟩ else ⟨0, 0, 0, (x (f - 15)).2⟩

/-- Second list of the pair number `f < 30`. -/
noncomputable def fundQ (x : ℕ → X × X) (f : ℕ) : CardinalData :=
  if f < 15 then ⟨0, 0, 0, (x f).2⟩ else ⟨ind (f - 15) 2, ind (f - 15) 0, ind (f - 15) 1,
    (x (f - 15)).1⟩

/-- The reference lists. -/
noncomputable def refX (r : Array (Coef × Coef)) (b : ℕ) : X × X :=
  (xref (aget r b).1, xref (aget r b).2)

lemma repP (r : Array (Coef × Coef)) (f : ℕ) : Rep (lstP r f) (fundP (refX r) f) := by
  unfold lstP fundP
  split
  · exact ⟨mem_isB _ _, mem_isB _ _, mem_isB _ _, rfl⟩
  · exact ⟨RB.mem_zero, RB.mem_zero, RB.mem_zero, rfl⟩

lemma repQ (r : Array (Coef × Coef)) (f : ℕ) : Rep (lstQ r f) (fundQ (refX r) f) := by
  unfold lstQ fundQ
  split
  · exact ⟨RB.mem_zero, RB.mem_zero, RB.mem_zero, rfl⟩
  · exact ⟨mem_isB _ _, mem_isB _ _, mem_isB _ _, rfl⟩

/-- The fundamental solutions are close to the reference lists. -/
def CloseT (r : Array (Coef × Coef)) (x : ℕ → X × X) : Prop :=
  ∀ b < 15, ‖(x b).1 - xref (aget r b).1‖ ≤ 1 / 10 ^ 9 ∧
    ‖(x b).2 - xref (aget r b).2‖ ≤ 1 / 10 ^ 9

lemma mem_tauDelta : tauDelta.Mem (1 / 10 ^ 9) := by
  have h := RB.mem_ofFrac 1 (q := 1000000000) (by norm_num)
  unfold tauDelta
  convert h using 1
  norm_num

lemma closeP {r : Array (Coef × Coef)} {x : ℕ → X × X} (hx : CloseT r x) {f : ℕ} (hf : f < 30) :
    ‖(fundP x f).x - xref (lstP r f).co‖ ≤ 1 / 10 ^ 9 := by
  unfold fundP lstP
  split
  · exact (hx f (by omega)).1
  · exact (hx (f - 15) (by omega)).2

lemma closeQ {r : Array (Coef × Coef)} {x : ℕ → X × X} (hx : CloseT r x) {f : ℕ} (hf : f < 30) :
    ‖(fundQ x f).x - xref (lstQ r f).co‖ ≤ 1 / 10 ^ 9 := by
  unfold fundQ lstQ
  split
  · exact (hx f (by omega)).2
  · exact (hx (f - 15) (by omega)).1

lemma ind_sum_le (b : ℕ) : |ind b 0| + |ind b 1| ≤ 10 := by
  unfold ind; split_ifs <;> norm_num

lemma extrasP (x : ℕ → X × X) (f : ℕ) : |(fundP x f).c₀| + |(fundP x f).d₀| ≤ 10 := by
  unfold fundP
  split
  · exact ind_sum_le _
  · norm_num

lemma lstQ_eq (r : Array (Coef × Coef)) {f : ℕ} (hf : f < 30) : lstQ r f = lstP r ((f + 15) % 30) := by
  unfold lstQ lstP
  split
  · have h : (f + 15) % 30 = f + 15 := by omega
    rw [h, if_neg (by omega)]
    congr 1
  · have h : (f + 15) % 30 = f - 15 := by omega
    rw [h, if_pos (by omega)]

lemma extrasQ (x : ℕ → X × X) (f : ℕ) : |(fundQ x f).c₀| + |(fundQ x f).d₀| ≤ 10 := by
  unfold fundQ
  split
  · norm_num
  · exact ind_sum_le _

structure TEnvOk (q : Quad) (r : Array (Coef × Coef)) : Prop where
  ctx : CtxOk q
  nrm : ∀ f < 30, checkNorm (lstP r f).co = true

lemma tenvOk_of_check (qs : String) (r : Array (Coef × Coef)) (hq : checkQuad qs = true)
    (hc : checkCtx (parseQuad qs) = true) (hr : checkRefT r = true) :
    TEnvOk (parseQuad qs) r := ⟨ctxOk_of_check qs hq hc, allUpto_spec hr⟩

/-! ### The environment -/

lemma mkTEnv_X (q : Quad) (r : Array (Coef × Coef)) : (mkTEnv q r).X = mkCtx q := by
  unfold mkTEnv; rfl

lemma mkTEnv_mu (q : Quad) (r : Array (Coef × Coef)) {f : ℕ} (hf : f < 30) :
    aget (mkTEnv q r).mu f = memo (2 * nPt q) (muH (mkCtx q) (lstP r f) (lstQ r f)
      (memo (6 * q.nq) (mass (mkCtx q) (lstP r f)))
      (memo (6 * q.nq) (mass (mkCtx q) (lstQ r f)))) := by
  have hf' : (f + 15) % 30 < 30 := Nat.mod_lt _ (by norm_num)
  unfold mkTEnv
  dsimp only
  rw [aget_memo _ hf, aget_memo _ hf, aget_memo _ hf', mkCtx_npt, mkCtx_nq, ← lstQ_eq r hf]

lemma mkTEnv_st (q : Quad) (r : Array (Coef × Coef)) {f : ℕ} (hf : f < 30) :
    aget (mkTEnv q r).st f = rowStat (aget (mkTEnv q r).mu f) (2 * nPt q) := by
  rw [mkTEnv_mu q r hf]
  have hf' : (f + 15) % 30 < 30 := Nat.mod_lt _ (by norm_num)
  unfold mkTEnv
  dsimp only
  rw [aget_memo _ hf, aget_memo _ hf, aget_memo _ hf, aget_memo _ hf', mkCtx_npt, mkCtx_nq,
    ← lstQ_eq r hf]

lemma mkTEnv_Vp (q : Quad) (r : Array (Coef × Coef)) {f : ℕ} (hf : f < 30) :
    aget (mkTEnv q r).Vp f = bigVT (lstP r f) := by
  unfold mkTEnv; dsimp only; rw [aget_memo _ hf]

lemma mkTEnv_Vq (q : Quad) (r : Array (Coef × Coef)) {f : ℕ} (hf : f < 30) :
    aget (mkTEnv q r).Vq f = bigVT (lstQ r f) := by
  unfold mkTEnv; dsimp only; rw [aget_memo _ hf]

attribute [local irreducible] mkTEnv

section env

variable {q : Quad} {r : Array (Coef × Coef)} (ok : TEnvOk q r)

/-- `(iπ f ρ)^k / k! e^{iπ f c}`. -/
noncomputable def phs (f : ℂ) (k : ℕ) (c ρ : ℝ) : ℂ :=
  (I * π * f * ρ) ^ k / (k.factorial : ℂ) * Complex.exp (I * π * f * c)

include ok in
lemma mem_phaseCol {cn rn K' k p : ℕ} (hcn : cn < 2 ^ 22) (hk : k < K') (hp : p < 2 * nPt q) :
    (aget (aget (phaseCol (mkCtx q) cn rn K') k) p).Mem
      (phs (fS q p) k ((cn : ℝ) / 8192) ((rn : ℝ) / 8192)) := by
  unfold phaseCol
  dsimp only
  rw [aget_memo _ hk, mkCtx_npt, aget_memo _ hp, aget_memo _ hp]
  have hrho : (RB.ofFrac (rn : ℤ) 8192).Mem ((rn : ℝ) / 8192) := mem_frac8192 rn
  set ρ : ℝ := (rn : ℝ) / 8192 with hρ
  set c : ℝ := (cn : ℝ) / 8192 with hc
  have hg : ((CB.mulRB (RB.ofFrac (rn : ℤ) 8192) (CB.mulRB piR (freqH (mkCtx q) p))).mulI).Mem
      (I * π * fS q p * ρ) := by
    have h1 := CB.mem_mulI (CB.mem_mulRB hrho (CB.mem_mulRB mem_piR (mem_freqH ok.ctx hp)))
    have e : I * ((ρ : ℂ) * ((π : ℂ) * fS q p)) = I * π * fS q p * ρ := by ring
    rwa [e] at h1
  have h0 : (powBits (tabH (mkCtx q) p) 22 0 cn).Mem (Complex.exp (I * π * fS q p * c)) := by
    have h1 := mem_powBits (tab := tabH (mkCtx q) p) (z := Complex.exp (I * π * fS q p / 8192))
      (len := 23) (fun j hj => mem_tabH ok.ctx hp hj) 22 0 cn (by norm_num) hcn
    have e : Complex.exp (I * π * fS q p / 8192) ^ (2 ^ 0 * cn) =
        Complex.exp (I * π * fS q p * c) := by
      rw [pow_zero, one_mul, exp_base_pow, hc]
      push_cast; rfl
    rwa [e] at h1
  have hk' : k ≤ K' - 1 := by omega
  rw [aget_iterArr _ _ hk']
  clear hk hk'
  induction k with
  | zero =>
    unfold phs
    simpa [iterFn] using h0
  | succ k ih =>
    rw [iterFn]
    have h := CB.mem_divNat (k := k + 1) (Nat.succ_pos k) (CB.mem_mul ih hg)
    have e : phs (fS q p) (k + 1) c ρ =
        phs (fS q p) k c ρ * (I * π * fS q p * ρ) / ((k + 1 : ℕ) : ℂ) := by
      unfold phs
      have h1 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
      have h2 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast
      field_simp
    rw [e]; exact h

lemma expSumR_eq (m f : ℕ → ℂ) (n k : ℕ) (c ρ : ℝ) :
    expSumR m f n k c ρ = (∑ p ∈ Finset.range n, m p * phs (f p) k c ρ).re := by
  unfold expSumR phs
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

lemma idx_lt {K' f k : ℕ} (hf : f < 30) (hk : k < K') : K' * f + k < 30 * K' := by
  calc K' * f + k < K' * f + K' := by omega
    _ = K' * (f + 1) := by ring
    _ ≤ K' * 30 := Nat.mul_le_mul_left _ hf
    _ = 30 * K' := by ring

lemma idx_div {K' f k : ℕ} (hk : k < K') : (K' * f + k) / K' = f ∧ (K' * f + k) % K' = k := by
  constructor
  · rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

/-- A column of phases gives the scaled derivative. -/
lemma mem_dotJet {f k : ℕ} (ok : TEnvOk q r) (hf : f < 30) {c ρ : ℝ} (hc0 : 0 ≤ c) (hc' : c ≤ 276)
    (hρ0 : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hk' : k ≤ 1 ∨ ρ ≤ 1 / 8) {P : Array CB}
    (hph : ∀ p < 2 * nPt q, (aget P p).Mem (phs (fS q p) k c ρ)) :
    (dotJet (mkTEnv q r) f P (rowStat P (2 * nPt q))).Mem
      (HJ (fundP (refX r) f) (fundQ (refX r) f) k c * ρ ^ k) := by
  unfold dotJet
  dsimp only
  rw [mkTEnv_X, mkCtx_npt, mkTEnv_st q r hf]
  set N := 2 * nPt q with hN
  set mu := aget (mkTEnv q r).mu f with hmu
  have rP := repP r f
  have rQ := repQ r f
  have hf' : (f + 15) % 30 < 30 := Nat.mod_lt _ (by norm_num)
  have hm : ∀ p < N, (aget mu p).Mem (mS q (fundP (refX r) f) (fundQ (refX r) f) p) := by
    intro p hp
    rw [hmu, mkTEnv_mu q r hf, aget_memo _ hp]
    exact mem_muH ok.ctx rP rQ hp
  have hdot := dot_bound N (aget mu) (aget P) _ _ hm hph (rowStat mu N).2 (rowStat P N).2
    (fun p hp => le_maxNat (fun p => (aget mu p).rad) hp)
    (fun p hp => le_maxNat (fun p => (aget P p).rad) hp)
  have e1 : (∑ p ∈ Finset.range N, (aget mu p).nrm) = (rowStat mu N).1 := by
    rw [rowStat, sumNat_eq]
  have e2 : (∑ p ∈ Finset.range N, (aget P p).nrm) = (rowStat P N).1 := by
    rw [rowStat, sumNat_eq]
  have e3 : (∑ p ∈ Finset.range N, ((aget mu p).re * (aget P p).re -
      (aget mu p).im * (aget P p).im)) = dotRe mu P N := by
    rw [dotRe, sumInt_eq]
  rw [e1, e2, e3, ← expSumR_eq] at hdot
  have n1 := (normOk_of_check (ok.nrm f hf) (extrasP (refX r) f)).1
  have n2 := (normOk_of_check (p := fundQ (refX r) f) (lstQ_eq r hf ▸ ok.nrm _ hf')
    (extrasQ (refX r) f)).1
  have hq := Hex_sub_expSum ok.ctx (lstP r f).co (lstQ r f).co rP.x rQ.x n1 n2 k (c := c) (ρ := ρ)
    hc0 hc' hρ0 hρ' hk'
  rw [Hex_eq_HJ] at hq
  set v := HJ (fundP (refX r) f) (fundQ (refX r) f) k c * ρ ^ k with hv
  set w := expSumR (mS q (fundP (refX r) f) (fundQ (refX r) f)) (fS q) N k c ρ with hw
  unfold RB.Mem
  dsimp only
  have hsplit : v * 2 ^ 80 - (shr (dotRe mu P N) : ℝ) =
      (v - w) * 2 ^ 80 + (w * 2 ^ 80 - (shr (dotRe mu P N) : ℝ)) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80)]
  refine (add_le_add hq hdot).trans (le_of_eq ?_)
  push_cast
  ring

include ok in
lemma mem_refJets {cn rn K' k f : ℕ} (hf : f < 30) (hcn : cn ≤ 276 * 8192) (hrn : rn ≤ 8192)
    (hk : k < K') (hk1 : k ≤ 1 ∨ rn ≤ 1024) :
    (aget (refJets (mkTEnv q r) cn rn K') (K' * f + k)).Mem
      (HJ (fundP (refX r) f) (fundQ (refX r) f) k ((cn : ℝ) / 8192) * ((rn : ℝ) / 8192) ^ k) := by
  unfold refJets
  dsimp only
  rw [aget_memo _ (idx_lt hf hk), (idx_div hk).1, (idx_div hk).2, aget_memo _ hk, mkTEnv_X,
    mkCtx_npt]
  have hc' : (cn : ℝ) / 8192 ≤ 276 := by
    rw [div_le_iff₀ (by norm_num)]
    have : (cn : ℝ) ≤ ((276 * 8192 : ℕ) : ℝ) := by exact_mod_cast hcn
    push_cast at this
    linarith
  have hρ' : (rn : ℝ) / 8192 ≤ 1 := by
    rw [div_le_one (by norm_num)]; exact_mod_cast hrn
  have hk' : k ≤ 1 ∨ (rn : ℝ) / 8192 ≤ 1 / 8 := by
    rcases hk1 with hk1 | hk1
    · exact Or.inl hk1
    · refine Or.inr ?_
      rw [div_le_iff₀ (by norm_num)]
      have : (rn : ℝ) ≤ 1024 := by exact_mod_cast hk1
      linarith
  exact mem_dotJet ok hf (by positivity) hc' (by positivity) hρ' hk'
    (fun p hp => mem_phaseCol ok (by omega) hk hp)

lemma fund_sub_data (x : ℕ → X × X) (r : Array (Coef × Coef)) (f : ℕ) :
    ((fundP x f).C = (fundP (refX r) f).C ∧ (fundP x f).c₀ = (fundP (refX r) f).c₀ ∧
      (fundP x f).d₀ = (fundP (refX r) f).d₀) ∧
    ((fundQ x f).C = (fundQ (refX r) f).C ∧ (fundQ x f).c₀ = (fundQ (refX r) f).c₀ ∧
      (fundQ x f).d₀ = (fundQ (refX r) f).d₀) := by
  unfold fundP fundQ
  split <;> exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

lemma fund_err {x : ℕ → X × X} (hx : CloseT r x) {f k : ℕ} (hf : f < 30) {s ρ : ℝ} (hs : 0 ≤ s)
    (hρ : 0 ≤ ρ) :
    |HJ (fundP x f) (fundQ x f) k s * ρ ^ k -
      HJ (fundP (refX r) f) (fundQ (refX r) f) k s * ρ ^ k| ≤ 1 / 10 ^ 9 * hU k s ρ := by
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := fund_sub_data x r f
  rw [HJ_sub _ _ _ _ a1 a2 a3 b1 b2 b3]
  have h := HJ_positive_bound (e1 := (fundP x f).x - (fundP (refX r) f).x)
    (e2 := (fundQ x f).x - (fundQ (refX r) f).x) (η := 1 / 10 ^ 9)
    (by rw [(repP r f).x]; exact closeP hx hf) (by rw [(repQ r f).x]; exact closeQ hx hf) k hs hρ
  unfold HJ Hex at h
  rw [one_pow, mul_one, div_mul_eq_mul_div] at h
  exact h

include ok in
lemma mem_fundJets {x : ℕ → X × X} (hx : CloseT r x) {cn rn K' k f : ℕ} (hf : f < 30)
    (hcn : cn ≤ 276 * 8192) (hrn : rn ≤ 8192) (hK : K' ≤ 24)
    (hk : k < K') (hk1 : k ≤ 1 ∨ rn ≤ 1024) :
    (aget (fundJets (mkTEnv q r) cn rn K') (K' * f + k)).Mem
      (HJ (fundP x f) (fundQ x f) k ((cn : ℝ) / 8192) * ((rn : ℝ) / 8192) ^ k) := by
  unfold fundJets
  dsimp only
  rw [aget_memo _ (idx_lt hf hk), (idx_div hk).2, aget_memo _ hk]
  refine RB.mem_widen _ (mem_refJets ok hf hcn hrn hk hk1) ?_
  have h := fund_err hx (f := f) (k := k) hf (s := (cn : ℝ) / 8192) (ρ := (rn : ℝ) / 8192)
    (by positivity) (by positivity)
  have hm := RB.mem_mul mem_tauDelta (mem_hUnit (cn := cn) (rn := rn) hk hK)
  exact (abs_le_hi hm h).trans (toNat_ge _)

/-! ### Remainders -/

noncomputable def VvalT (p : CardinalData) (co : Coef) : ℝ :=
  25 * |p.C| + 198 * (|p.c₀| + |p.d₀| + nref co + 1 / 10 ^ 9)

lemma mem_bigVT {L : ListD} {p : CardinalData} (r : Rep L p) : (bigVT L).Mem (VvalT p L.co) := by
  have h1 := RB.mem_mulInt 25 (mem_absB r.C)
  have h2 := RB.mem_mulInt 198 (RB.mem_add (RB.mem_add (RB.mem_add (mem_absB r.c0)
    (mem_absB r.d0)) (mem_normRef L.co)) mem_tauDelta)
  have h := RB.mem_add h1 h2
  unfold VvalT
  have e : ((25 : ℤ) : ℝ) = 25 := by norm_num
  have e' : ((198 : ℤ) : ℝ) = 198 := by norm_num
  rw [e, e'] at h
  exact h

lemma VTbound {p : CardinalData} {co : Coef} (hx : ‖p.x - xref co‖ ≤ 1 / 10 ^ 9) :
    25 * |p.C| + densityBound * (|p.c₀| + |p.d₀| + ‖p.x‖) ≤ VvalT p co := by
  unfold VvalT
  have h1 : ‖p.x‖ ≤ nref co + 1 / 10 ^ 9 :=
    (norm_le_norm_add_norm_sub' p.x (xref co)).trans (add_le_add (norm_xref_le co) hx)
  have h2 : 0 ≤ |p.c₀| + |p.d₀| + ‖p.x‖ := by positivity
  have h3 := mul_le_mul densityBound_le
    (show |p.c₀| + |p.d₀| + ‖p.x‖ ≤ |p.c₀| + |p.d₀| + nref co + 1 / 10 ^ 9 by linarith)
    h2 (by norm_num)
  linarith

lemma HJ_abs_le {p₁ p₂ : CardinalData} {V₁ V₂ : ℝ}
    (h₁ : 25 * |p₁.C| + densityBound * (|p₁.c₀| + |p₁.d₀| + ‖p₁.x‖) ≤ V₁)
    (h₂ : 25 * |p₂.C| + densityBound * (|p₂.c₀| + |p₂.d₀| + ‖p₂.x‖) ≤ V₂) (k : ℕ) {s t ρ : ℝ}
    (ht : 0 ≤ t) (hs : t ≤ s) (hρ : 0 ≤ ρ) :
    |HJ p₁ p₂ k s| * ρ ^ k ≤ V₁ * ((π * ρ) ^ k / (k.factorial : ℝ)) +
      V₂ * (29 / 10) * ((1173 / 100 * ρ) ^ k / (k.factorial : ℝ)) *
        Real.exp (-(1877 / 10000 * t)) := by
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hd := OAI.SharpPlanar.densityBound_nonneg
  have hA : |cardinalSeries p₁ k s| ≤ V₁ * π ^ k :=
    (abs_cardinalSeries_le p₁ k s).trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
  have hV20 : 0 ≤ 25 * |p₂.C| + densityBound * (|p₂.c₀| + |p₂.d₀| + ‖p₂.x‖) := by positivity
  have hB : |K p₂ k s| ≤ V₂ *
      (29 / 10 * (1173 / 100) ^ k * Real.exp (-(1877 / 10000) * t)) := by
    have h := OAI.SharpPlanar.K_bound p₂ k (ht.trans hs)
    rcases kernelEnvelope_le k hs with h' | h'
    · exact h.trans (mul_le_mul h₂ h' (OAI.SharpPlanar.kernelEnvelope_nonneg _ _) (hV20.trans h₂))
    · exact absurd h' (not_lt.mpr ht)
  unfold HJ Hex
  rw [one_pow, mul_one, abs_div, abs_of_pos hfac]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add hA hB)) hfac.le) (pow_nonneg hρ k)).trans (le_of_eq ?_)
  have e3 : -(1877 / 10000 : ℝ) * t = -(1877 / 10000 * t) := by ring
  rw [e3, mul_pow π ρ, mul_pow (1173 / 100 : ℝ) ρ]
  ring

lemma mem_fundRem {x : ℕ → X × X} (hx : CloseT r x) {cn rn K' f : ℕ} (hf : f < 30) (hK : K' ≤ 23) :
    ∃ B : ℝ, (aget (fundRem (mkTEnv q r) cn rn K') f).Mem B ∧
      ∀ s : ℝ, ((cn - rn : ℕ) : ℝ) / 8192 ≤ s →
        |HJ (fundP x f) (fundQ x f) K' s| * ((rn : ℝ) / 8192) ^ K' ≤ B := by
  have hρm : (RB.ofFrac (rn : ℤ) 8192).Mem ((rn : ℝ) / 8192) := mem_frac8192 rn
  have htm : (RB.ofFrac ((cn - rn : ℕ) : ℤ) 8192).Mem (((cn - rn : ℕ) : ℝ) / 8192) :=
    mem_frac8192 (cn - rn)
  have he := mem_rbexp (RB.mem_neg (RB.mem_mul mem_kenvR htm))
  have ha := mem_expSeq (RB.mem_ofInt 1) (RB.mem_mul mem_piR hρm) hK
  have hb := mem_expSeq (RB.mem_ofInt 1) (RB.mem_mul mem_c1173 hρm) hK
  have m₁ := mem_bigVT (repP r f)
  have m₂ := mem_bigVT (repQ r f)
  have hmem := RB.mem_add (RB.mem_mul m₁ ha)
    (RB.mem_mul (RB.mem_mul (RB.mem_mul m₂ mem_c29) hb) he)
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := fund_sub_data x r f
  have v₁ : VvalT (fundP x f) (lstP r f).co = VvalT (fundP (refX r) f) (lstP r f).co := by
    unfold VvalT; rw [a1, a2, a3]
  have v₂ : VvalT (fundQ x f) (lstQ r f).co = VvalT (fundQ (refX r) f) (lstQ r f).co := by
    unfold VvalT; rw [b1, b2, b3]
  have w₁ := VTbound (closeP hx hf)
  have w₂ := VTbound (closeQ hx hf)
  rw [v₁] at w₁
  rw [v₂] at w₂
  have hd : aget (fundRem (mkTEnv q r) cn rn K') f =
      bigVT (lstP r f) * aget (expSeq (RB.ofInt 1) (piR * RB.ofFrac (rn : ℤ) 8192)) K' +
        bigVT (lstQ r f) * c29 * aget (expSeq (RB.ofInt 1) (c1173 * RB.ofFrac (rn : ℤ) 8192)) K' *
          rbexp (-(kenvR * RB.ofFrac ((cn - rn : ℕ) : ℤ) 8192)) := by
    unfold fundRem
    dsimp only
    rw [aget_memo _ hf, mkTEnv_Vp q r hf, mkTEnv_Vq q r hf]
  rw [hd]
  refine ⟨_, hmem, fun s hs => (HJ_abs_le w₁ w₂ K' (by positivity) hs (by positivity)).trans
    (le_of_eq ?_)⟩
  push_cast; ring

end env

end LJCheck
