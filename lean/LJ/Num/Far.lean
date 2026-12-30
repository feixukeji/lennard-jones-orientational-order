import LJ.Num.Tail
import LJ.FiniteBlock

/-! The tail `s ≥ 89.5`: the barrier `P(s) ≥ (s-m)²/2` and `|Z''|` small. -/

open Set
open scoped Real

namespace LJCheck

open OAI.SharpPlanar (b b_pos h h_pos Node X CardinalData Pmoment cardinalSeries cardinal K
  positiveData Q D P densityBound kernelEnvelope basisMoment residues)
open LJ (data1 data2 extras Hf Hf' T1 T1' T2 T2' sys rhs aLJ kappa trunc truncFun)

attribute [local irreducible] mkA6 kappaR zetaR memo mkCtx mkEnv

set_option linter.unusedSectionVars false
variable [LJ.Pot] [PotB] [PotOk]

/-! ### The sine product -/

noncomputable def PJ (k : ℕ) (s : ℝ) : ℝ := Pmoment k s / (k.factorial : ℝ)

/-- Jet of `(s - m)² / 2`. -/
noncomputable def qj (m : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  if k = 0 then (s - m) ^ 2 / 2 else if k = 1 then s - m else if k = 2 then 1 / 2 else 0

noncomputable def GP (m : ℝ) (k : ℕ) (s : ℝ) : ℝ := PJ k s - qj m k s

lemma isJet_PJ : IsJet PJ := by
  intro k s _
  have h := (OAI.SharpPlanar.Pmoment_hasDerivAt k s).div_const (k.factorial : ℝ)
  refine h.congr_deriv ?_
  unfold PJ
  have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have h2 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.factorial_succ]
  push_cast
  field_simp

lemma isJet_qj (m : ℝ) : IsJet (qj m) := by
  intro k s _
  match k with
  | 0 =>
    have e : qj m 0 = fun s => (s - m) ^ 2 / 2 := by funext x; simp [qj]
    rw [e]
    have := (((hasDerivAt_id s).sub_const m).pow 2).div_const 2
    refine this.congr_deriv ?_
    simp [qj]
  | 1 =>
    have e : qj m 1 = fun s => s - m := by funext x; simp [qj]
    rw [e]
    refine ((hasDerivAt_id s).sub_const m).congr_deriv ?_
    simp [qj]; norm_num
  | 2 =>
    have e : qj m 2 = fun _ => (1 : ℝ) / 2 := by funext x; simp [qj]
    rw [e]
    refine (hasDerivAt_const s (1 / 2 : ℝ)).congr_deriv ?_
    simp [qj]
  | (n + 3) =>
    have e : qj m (n + 3) = fun _ => (0 : ℝ) := by funext x; simp [qj]
    rw [e]
    refine (hasDerivAt_const s (0 : ℝ)).congr_deriv ?_
    simp [qj]

lemma isJet_GP (m : ℝ) : IsJet (GP m) := isJet_PJ.sub (isJet_qj m)

section p

variable {q : Quad} (ok : CtxOk q)

include ok in
lemma mem_pJet {cn rn K' k : ℕ} (hcn : cn < 2 ^ 22) (hk : k < K') :
    (aget (pJet (mkCtx q) cn rn K') k).Mem
      (PJ k ((cn : ℝ) / 8192) * ((rn : ℝ) / 8192) ^ k) := by
  have hn := ok.quad.nq
  have hN : nPt q = 6 * 180 + 7 := by rw [nPt, hn]
  have h6 : 6 * (mkCtx q).nq = 6 * 180 := by rw [mkCtx_nq, hn]
  unfold pJet
  have h := mem_expJet (mu := PcP) (freq := fun l => CB.ofRB (RB.ofFrac (l : ℤ) 6))
    (tab := fun l => aget (mkCtx q).tTab (6 * (mkCtx q).nq + l)) (m := Pp)
    (f := fun l => (((l : ℝ) / 6 : ℝ) : ℂ)) (n := 7) (cn := cn) (rn := rn) (K := K') (k := k)
    (fun l _ => mem_PcP l)
    (fun l _ => CB.mem_ofRB (mem_ofFrac_nat l 6 (by norm_num)))
    (fun l hl j hj => by
      have hlt : 6 * 180 + l < nPt q := by omega
      have hnl : ¬ 6 * 180 + l < 6 * q.nq := by omega
      have htv : tv q (6 * 180 + l) = (l : ℝ) / 6 := by
        unfold tv
        rw [if_neg hnl, show 6 * 180 + l - 6 * q.nq = l by omega]
      have h := mem_tTab hlt (j := j) (by omega)
      rw [htv] at h
      rw [h6]
      exact h)
    hcn hk
  have e : expSumR Pp (fun l => (((l : ℝ) / 6 : ℝ) : ℂ)) 7 k ((cn : ℝ) / 8192)
      ((rn : ℝ) / 8192) = PJ k ((cn : ℝ) / 8192) * ((rn : ℝ) / 8192) ^ k := by
    unfold expSumR PJ
    rw [Pmoment_eq_atoms, div_mul_eq_mul_div, mul_comm (Complex.re _) (((rn : ℝ) / 8192) ^ k),
      ← Complex.re_ofReal_mul, ← Complex.div_natCast_re, Finset.mul_sum, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast
    rw [mul_pow (Complex.I * (π : ℂ) * ((l : ℂ) / 6))]
    ring
  rwa [e] at h

include ok in
lemma mem_gPJet {m cn rn k : ℕ} (hcn : cn < 2 ^ 22) (hk : k < 16) :
    (aget (gPJet (mkCtx q) m cn rn) k).Mem
      (GP m k ((cn : ℝ) / 8192) * ((rn : ℝ) / 8192) ^ k) := by
  set c : ℝ := (cn : ℝ) / 8192 with hc
  set ρ : ℝ := (rn : ℝ) / 8192 with hρ
  have hu : (RB.ofFrac ((cn : ℤ) - 8192 * m) 8192).Mem (c - m) := by
    have h := RB.mem_ofFrac ((cn : ℤ) - 8192 * m) (q := 8192) (by norm_num)
    have e : c - m = ((((cn : ℤ) - 8192 * m) : ℤ) : ℝ) / ((8192 : ℕ) : ℝ) := by
      rw [hc]; push_cast; ring
    rw [e]; exact h
  have hρm : (RB.ofFrac (rn : ℤ) 8192).Mem ρ := mem_frac8192 rn
  have hP : ∀ j < 16, (aget (pJet (mkCtx q) cn rn 16) j).Mem (PJ j c * ρ ^ j) :=
    fun j hj => mem_pJet ok hcn hj
  have dv2 : ∀ {a : RB} {x : ℝ}, a.Mem x → (a.divNat 2).Mem (x / 2) := by
    intro a x h; simpa using RB.mem_divNat (k := 2) (by norm_num) h
  unfold gPJet
  dsimp only
  rw [aget_memo _ hk]
  unfold GP qj
  split
  · rename_i h0
    subst h0
    have h := RB.mem_sub (hP 0 (by norm_num)) (dv2 (RB.mem_mul hu hu))
    have e : (PJ 0 c - (c - m) ^ 2 / 2) * ρ ^ 0 = PJ 0 c * ρ ^ 0 - (c - m) * (c - m) / 2 := by
      ring
    rw [e]; exact h
  split
  · rename_i h1
    subst h1
    have h := RB.mem_sub (hP 1 (by norm_num)) (RB.mem_mul hu hρm)
    have e : (PJ 1 c - (c - m)) * ρ ^ 1 = PJ 1 c * ρ ^ 1 - (c - m) * ρ := by ring
    rw [e]; exact h
  split
  · rename_i h2
    subst h2
    have h := RB.mem_sub (hP 2 (by norm_num)) (dv2 (RB.mem_mul hρm hρm))
    have e : (PJ 2 c - 1 / 2) * ρ ^ 2 = PJ 2 c * ρ ^ 2 - ρ * ρ / 2 := by ring
    rw [e]; exact h
  · rw [sub_zero]; exact hP k hk

lemma pRem_bound (m : ℝ) (rn : ℕ) (x : ℝ) :
    |GP m 16 x| * ((rn : ℝ) / 8192) ^ 16 * 2 ^ 80 ≤ (pRem rn : ℝ) := by
  set ρ : ℝ := (rn : ℝ) / 8192 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρm : (RB.ofFrac (rn : ℤ) 8192).Mem ρ := mem_frac8192 rn
  have e : GP m 16 x = PJ 16 x := by
    unfold GP qj; simp
  have h1 := mem_expSeq (RB.mem_ofInt 1) (RB.mem_mul mem_piR hρm) (j := 16) (by norm_num)
  have h2 := RB.mem_mulInt 25 h1
  have h3 := RB.le_hi h2
  unfold pRem
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h3
  rw [e]
  unfold PJ
  rw [abs_div, Nat.abs_cast, Int.cast_one, one_mul, mul_pow]
  have h4 := LJ.abs_Pmoment_le 16 x
  have hfac : (0 : ℝ) < ((16 : ℕ).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos 16
  have e2 : ((25 : ℤ) : ℝ) = 25 := by norm_num
  rw [e2, div_mul_eq_mul_div, ← mul_div_assoc, ← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (pow_nonneg hρ0 16)) hfac.le

include ok in
lemma pCellData {m cn rn : ℕ} (hcn : cn < 2 ^ 22) :
    CellData (GP m) ((cn : ℝ) / 8192) ((rn : ℝ) / 8192) (gPJet (mkCtx q) m cn rn) #[]
      (pRem rn) 16 := by
  refine ⟨fun k hk => ⟨_, mem_gPJet ok hcn hk, ?_⟩, fun x _ => pRem_bound _ _ _⟩
  have e : aget (#[] : Array ℤ) k = 0 := by
    unfold aget; simp [Array.getD]
  rw [sub_self, abs_zero, zero_mul, e, Int.cast_zero]

include ok in
lemma pRegCheck_sound {m : ℕ} :
    ∀ (f lo hi : ℕ), 0 < lo → hi ≤ 51200 → pRegCheck (mkCtx q) m f lo hi = true →
      ∀ s ∈ Icc ((lo : ℝ) / 4096) ((hi : ℝ) / 4096), 0 ≤ GP m 0 s := by
  intro f
  induction f with
  | zero => intro lo hi _ _ h; simp [pRegCheck] at h
  | succ f ih =>
    intro lo hi hlo hhi h s hs
    rw [pRegCheck, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      decide_eq_true_iff] at h
    rcases h with h | ⟨⟨hlt, h1⟩, h2⟩
    · unfold pValCheck at h
      simp only [Bool.and_eq_true, decide_eq_true_iff] at h
      obtain ⟨⟨h0, _⟩, hlb⟩ := h
      have hlh : lo ≤ hi := by omega
      have e1 : ((lo + hi : ℕ) : ℝ) / 8192 - ((hi - lo : ℕ) : ℝ) / 8192 = (lo : ℝ) / 4096 := by
        rw [Nat.cast_add, Nat.cast_sub hlh]; ring
      have e2 : ((lo + hi : ℕ) : ℝ) / 8192 + ((hi - lo : ℕ) : ℝ) / 8192 = (hi : ℝ) / 4096 := by
        rw [Nat.cast_add, Nat.cast_sub hlh]; ring
      have h0' : (0 : ℝ) < ((hi - lo : ℕ) : ℝ) := by exact_mod_cast h0
      have hrc : ((hi - lo : ℕ) : ℝ) < ((lo + hi : ℕ) : ℝ) := by
        exact_mod_cast (by omega : hi - lo < lo + hi)
      refine le_of_lt (pos_of_lbVal (isJet_GP m) (c := ((lo + hi : ℕ) : ℝ) / 8192)
        (ρ := ((hi - lo : ℕ) : ℝ) / 8192) (by positivity)
        (div_lt_div_of_pos_right hrc (by norm_num)) (by norm_num)
        (pCellData ok (by omega)) hlb ?_)
      rw [e1, e2]; exact hs
    · rcases le_total s ((((lo + hi) / 2 : ℕ) : ℝ) / 4096) with hm | hm
      · exact ih lo _ hlo (by omega) h1 s ⟨hs.1, hm⟩
      · exact ih _ hi (by omega) hhi h2 s ⟨hm, hs.2⟩

include ok in
lemma pPiece_sound {m lo hi : ℕ} (hm : m % 12 ∈ residues) (hm1 : 1 ≤ m) (hm12 : m ≤ 12)
    (hlo : 0 < lo) (hhi : hi ≤ 51200) (h : pPiece (mkCtx q) m lo hi = true) :
    ∀ s ∈ Icc ((lo : ℝ) / 4096) ((hi : ℝ) / 4096), (s - m) ^ 2 / 2 ≤ P s := by
  unfold pPiece at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hG0 : ∀ s : ℝ, 0 ≤ GP m 0 s → (s - m) ^ 2 / 2 ≤ P s := by
    intro s hs
    unfold GP qj PJ at hs
    rw [OAI.SharpPlanar.Pmoment_zero] at hs
    simp at hs
    exact hs
  intro s hs
  apply hG0
  have e256a : ((4096 * m - 256 : ℕ) : ℝ) / 4096 = (m : ℝ) - 1 / 16 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e256b : ((4096 * m + 256 : ℕ) : ℝ) / 4096 = (m : ℝ) + 1 / 16 := by
    push_cast; ring
  rcases le_or_gt s (((4096 * m - 256 : ℕ) : ℝ) / 4096) with h4 | h4
  · exact pRegCheck_sound ok _ _ _ hlo (by omega) h1 s ⟨hs.1, h4⟩
  rcases le_or_gt s (((4096 * m + 256 : ℕ) : ℝ) / 4096) with h5 | h5
  · rcases eq_or_ne s (m : ℝ) with hsm | hsm
    · have hz := (OAI.SharpPlanar.Pmoment_node_data m hm).1
      subst hsm
      unfold GP qj PJ
      simp [hz]
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have ec : ((8192 * m : ℕ) : ℝ) / 8192 = (m : ℝ) := by push_cast; ring
    have er : ((512 : ℕ) : ℝ) / 8192 = 1 / 16 := by norm_num
    have hz0 : GP m 0 m = 0 := by
      have hz := (OAI.SharpPlanar.Pmoment_node_data m hm).1
      unfold GP qj PJ; simp [hz]
    have hz1 : GP m 1 m = 0 := by
      have hz := (OAI.SharpPlanar.Pmoment_node_data m hm).2.1
      unfold GP qj PJ; simp [hz]
    unfold pNodeCheck at h2
    rw [decide_eq_true_iff] at h2
    refine le_of_lt (pos_of_lbSecond (isJet_GP m) (c := ((8192 * m : ℕ) : ℝ) / 8192)
      (ρ := ((512 : ℕ) : ℝ) / 8192) (by norm_num) (by rw [ec, er]; linarith) (by norm_num)
      (pCellData ok (by omega)) h2 (by rw [ec]; exact hz0) (by rw [ec]; exact hz1) ?_
      (by rw [ec]; exact hsm))
    rw [ec, er, ← e256a, ← e256b]
    exact ⟨h4.le, h5⟩
  · exact pRegCheck_sound ok _ _ _ (by omega) hhi h3 s ⟨h5.le, hs.2⟩

end p

lemma P_add_twelve (s : ℝ) : P (s + 12) = P s := by
  unfold P
  refine Finset.prod_congr rfl fun a _ => ?_
  have e : π * (s + 12 - a) / 12 = π * (s - a) / 12 + π := by ring
  rw [e, Real.sin_add_pi]; ring

lemma P_add_mul (s : ℝ) (k : ℕ) : P (s + 12 * k) = P s := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : s + 12 * ((k + 1 : ℕ) : ℝ) = (s + 12 * k) + 12 := by push_cast; ring
    rw [e, P_add_twelve, ih]

/-- The barrier: for `s ≥ 89.5` the nearest node `m ≥ 91` satisfies `P(s) ≥ (s-m)²/2`. -/
lemma barrier {q : Quad} (ok : CtxOk q) (hc : checkPCore (mkCtx q) = true) {s : ℝ}
    (hs : 179 / 2 ≤ s) :
    ∃ m : ℕ, 91 ≤ m ∧ m % 12 ∈ residues ∧ |s - m| ≤ 3 / 2 ∧ (s - m) ^ 2 / 2 ≤ P s := by
  unfold checkPCore at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨h1, h3⟩, h4⟩, h7⟩, h9⟩, h12⟩ := hc
  set k : ℕ := ⌊(s - 1 / 2) / 12⌋₊ with hk
  have hx : 0 ≤ (s - 1 / 2) / 12 := by
    have : (0 : ℝ) ≤ s - 1 / 2 := by linarith
    positivity
  have hk1 := Nat.floor_le hx
  have hk2 := Nat.lt_floor_add_one ((s - 1 / 2) / 12)
  rw [← hk] at hk1 hk2
  have hk7 : 7 ≤ k := by
    rw [hk]
    refine Nat.le_floor ?_
    push_cast; linarith
  set t : ℝ := s - 12 * k with ht
  have ht1 : 1 / 2 ≤ t := by rw [ht]; linarith
  have ht2 : t ≤ 25 / 2 := by rw [ht]; linarith
  have hPt : P s = P t := by
    have e : s = t + 12 * k := by rw [ht]; ring
    conv_lhs => rw [e]
    exact P_add_mul t k
  have fin : ∀ (m0 lo hi : ℕ), m0 % 12 ∈ residues → 1 ≤ m0 → m0 ≤ 12 → 0 < lo → hi ≤ 51200 →
      pPiece (mkCtx q) m0 lo hi = true → t ∈ Icc ((lo : ℝ) / 4096) ((hi : ℝ) / 4096) →
      |t - m0| ≤ 3 / 2 → 91 ≤ m0 + 12 * k →
      ∃ m : ℕ, 91 ≤ m ∧ m % 12 ∈ residues ∧ |s - m| ≤ 3 / 2 ∧ (s - m) ^ 2 / 2 ≤ P s := by
    intro m0 lo hi hres h1m hm12 hlo hhi hp hmem habs h91
    refine ⟨m0 + 12 * k, h91, ?_, ?_, ?_⟩
    · rwa [Nat.add_mul_mod_self_left]
    all_goals
      have e : s - ((m0 + 12 * k : ℕ) : ℝ) = t - m0 := by rw [ht]; push_cast; ring
      rw [e]
    · exact habs
    · rw [hPt]
      exact pPiece_sound ok hres h1m hm12 hlo hhi hp t hmem
  rcases lt_or_ge t 2 with c1 | c1
  · have hk8 : 8 ≤ k := by
      by_contra hc
      have : k = 7 := by omega
      rw [this] at ht
      have : (11 / 2 : ℝ) ≤ t := by rw [ht]; push_cast; linarith
      linarith
    refine fin 1 2048 8192 (by decide) le_rfl (by norm_num) (by norm_num) (by norm_num) h1
      ⟨by norm_num; linarith, by norm_num; linarith⟩ (by rw [abs_le]; constructor <;> push_cast <;> linarith)
      (by omega)
  rcases lt_or_ge t (7 / 2) with c3 | c3
  · have hk8 : 8 ≤ k := by
      by_contra hc
      have : k = 7 := by omega
      rw [this] at ht
      have : (11 / 2 : ℝ) ≤ t := by rw [ht]; push_cast; linarith
      linarith
    refine fin 3 8192 14336 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h3
      ⟨by norm_num; linarith, by norm_num; linarith⟩ (by rw [abs_le]; constructor <;> push_cast <;> linarith)
      (by omega)
  rcases lt_or_ge t (11 / 2) with c4 | c4
  · have hk8 : 8 ≤ k := by
      by_contra hc
      have : k = 7 := by omega
      rw [this] at ht
      have : (11 / 2 : ℝ) ≤ t := by rw [ht]; push_cast; linarith
      linarith
    refine fin 4 14336 22528 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h4
      ⟨by norm_num; linarith, by norm_num; linarith⟩ (by rw [abs_le]; constructor <;> push_cast <;> linarith)
      (by omega)
  rcases lt_or_ge t 8 with c7 | c7
  · exact fin 7 22528 32768 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h7
      ⟨by norm_num; linarith, by norm_num; linarith⟩ (by rw [abs_le]; constructor <;> push_cast <;> linarith)
      (by omega)
  rcases lt_or_ge t (21 / 2) with c9 | c9
  · exact fin 9 32768 43008 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h9
      ⟨by norm_num; linarith, by norm_num; linarith⟩ (by rw [abs_le]; constructor <;> push_cast <;> linarith)
      (by omega)
  · exact fin 12 43008 51200 (by decide) (by norm_num) le_rfl (by norm_num) le_rfl h12
      ⟨by norm_num; linarith, by norm_num; linarith⟩ (by rw [abs_le]; constructor <;> push_cast <;> linarith)
      (by omega)

/-! ### The targets far out -/

lemma abs_coefR_le (i : ℕ) (hi : i < 6) : |coefR (i + 1)| ≤ 10000 := by
  have a6 := LJ.potB_bounds
  have a12 := LJ.potA_bounds
  have k := kappa_bounds
  have k0 : (0 : ℝ) ≤ kappa := LJ.kappa_pos.le
  have k2 : kappa * kappa ≤ 1369 / 100 := by
    have := mul_le_mul k.2 k.2 k0 (by norm_num); linarith
  have k3 : kappa * kappa * kappa ≤ 51 := by
    have := mul_le_mul k2 k.2 k0 (by norm_num); linarith
  have k4 : kappa * kappa * kappa * kappa ≤ 189 := by
    have := mul_le_mul k3 k.2 k0 (by norm_num); linarith
  have k5 : kappa * kappa * kappa * kappa * kappa ≤ 700 := by
    have := mul_le_mul k4 k.2 k0 (by norm_num); linarith
  have p6 : (0 : ℝ) ≤ LJ.Pot.B := by linarith [a6.1]
  have p12 : (0 : ℝ) ≤ LJ.Pot.A := by linarith [a12.1]
  have m : ∀ x B : ℝ, 0 ≤ x → x ≤ B → 0 ≤ LJ.Pot.A * x ∧ LJ.Pot.A * x ≤ 4 * B :=
    fun x B hx hB => ⟨mul_nonneg p12 hx, mul_le_mul a12.2 hB hx (by norm_num)⟩
  have m6 : ∀ x B : ℝ, 0 ≤ x → x ≤ B → 0 ≤ LJ.Pot.B * x ∧ LJ.Pot.B * x ≤ 2 * B :=
    fun x B hx hB => ⟨mul_nonneg p6 hx, mul_le_mul a6.2 hB hx (by norm_num)⟩
  have kk0 : 0 ≤ kappa * kappa := mul_nonneg k0 k0
  have h5 := m _ _ (mul_nonneg (mul_nonneg (mul_nonneg kk0 k0) k0) k0) k5
  have h4 := m _ _ (mul_nonneg (mul_nonneg kk0 k0) k0) k4
  have h3 := m _ _ (mul_nonneg kk0 k0) k3
  have h2 := m _ _ kk0 k2
  have h1 := m _ _ k0 k.2
  have g2 := m6 _ _ kk0 k2
  have g1 := m6 _ _ k0 k.2
  rw [abs_le]
  interval_cases i <;> simp only [coefR, Nat.reduceAdd] <;>
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2,
      g1.1, g1.2, g2.1, g2.2, a6.1, a6.2, a12.1, a12.2]

lemma rate_bounds : 2 ≤ rate ∧ rate ≤ 26 / 10 := by
  unfold rate
  have k := kappa_bounds
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hh : h = 2 / 5 := rfl
  rw [hh]
  constructor <;> linarith [k.1, k.2]

lemma abs_EJ_le {j : ℕ} (hj : j ≤ 2) {s : ℝ} (hs : 0 ≤ s) : |EJ j s| ≤ 7 * Real.exp (-2 * s) := by
  have r := rate_bounds
  have r0 : (0 : ℝ) ≤ rate := by linarith [r.1]
  unfold EJ
  rw [abs_mul, abs_div, abs_pow, abs_neg, abs_of_nonneg r0, Nat.abs_cast,
    abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (by norm_num)
  · have hfac : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    refine (div_le_self (pow_nonneg r0 j) hfac).trans ?_
    interval_cases j
    · norm_num
    · rw [pow_one]; linarith [r.2]
    · have := mul_le_mul r.2 r.2 r0 (by norm_num)
      rw [sq]; linarith
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg r.1) hs)

lemma abs_LJ_le {l : ℕ} (hl : l ≤ 2) {s : ℝ} (hs : 1 ≤ s) : |LJ_ l s| ≤ 1300000 := by
  unfold LJ_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ i ∈ Finset.range 6, |coefR (i + 1) * LqJ (i + 1) l s| ≤ 10000 * 21 := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [abs_mul]
    refine mul_le_mul (abs_coefR_le i hi') ?_ (abs_nonneg _) (by norm_num)
    unfold LqJ
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
      abs_inv, abs_pow, abs_of_nonneg (by linarith : (0 : ℝ) ≤ s)]
    have h1 : ((s ^ (i + 1 + l))⁻¹ : ℝ) ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hs)
    have h2 : ((i + 1 + l - 1).choose l : ℝ) ≤ 21 := by
      have : (i + 1 + l - 1).choose l ≤ 21 := by
        interval_cases l <;> interval_cases i <;> decide
      exact_mod_cast this
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) h1).trans h2
  refine (Finset.sum_le_sum hb).trans ?_
  norm_num

lemma abs_T1J_le {k : ℕ} (hk : k ≤ 2) {s : ℝ} (hs : 1 ≤ s) :
    |T1J k s| ≤ 30000000 * Real.exp (-2 * s) := by
  unfold T1J
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ j ∈ Finset.range (k + 1), |EJ j s * LJ_ (k - j) s| ≤
      7 * Real.exp (-2 * s) * 1300000 := by
    intro j hj
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [abs_mul]
    exact mul_le_mul (abs_EJ_le (by omega) (by linarith)) (abs_LJ_le (by omega) hs) (abs_nonneg _)
      (by positivity)
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have p := Real.exp_pos (-2 * s)
  have h3 : ((k + 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : k + 1 ≤ 3)
  have := mul_le_mul_of_nonneg_right h3
    (show (0 : ℝ) ≤ 7 * Real.exp (-2 * s) * 1300000 by positivity)
  linarith

lemma abs_VJ_far {l : ℕ} (hl : l ≤ 2) {y : ℝ} (hy : 1 ≤ y) :
    |VJ l y| ≤ 100000 * Real.exp (-(kappa * y)) := by
  have k := kappa_bounds
  have k0 : (0 : ℝ) < kappa := LJ.kappa_pos
  have hky : 1 ≤ kappa * y := by
    have := mul_le_mul k.1 hy (by norm_num : (0 : ℝ) ≤ 1) k0.le
    linarith
  have hky0 : 0 < kappa * y := by linarith
  have hE : ∀ p : ℤ, (l : ℤ) ≤ p → |EiJet p l (kappa * y)| ≤ Real.exp (-(kappa * y)) := by
    intro p hp
    unfold EiJet
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast,
      abs_of_nonneg (Ei_nonneg _ _)]
    have hfac : (1 : ℝ) ≤ (l.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos l
    have h1 : (1 : ℝ) / (l.factorial : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hfac
    have h2 : Ei (p - l) (kappa * y) ≤ Real.exp (-(kappa * y)) :=
      (Ei_le_exp (by omega) hky0).trans (div_le_self (Real.exp_pos _).le hky)
    have := mul_le_mul h1 h2 (Ei_nonneg _ _) zero_le_one
    rwa [one_mul] at this
  have kl : kappa ^ l ≤ 14 := by
    have h1 : kappa ^ l ≤ (37 / 10) ^ l := pow_le_pow_left₀ k0.le k.2 l
    have h2 : ((37 : ℝ) / 10) ^ l ≤ (37 / 10) ^ 2 := pow_le_pow_right₀ (by norm_num) hl
    exact h1.trans (h2.trans (by norm_num))
  have c6 : |cv6R| ≤ 30 := by
    have h := abs_coefR_le 0 (by norm_num)
    have a12 := LJ.potA_bounds
    have p12 : (0 : ℝ) ≤ LJ.Pot.A := by linarith [a12.1]
    have k5 : kappa * kappa * kappa * kappa * kappa ≤ 700 := by
      have e : kappa * kappa * kappa * kappa * kappa = kappa ^ 5 := by ring
      rw [e]
      exact (pow_le_pow_left₀ k0.le k.2 5).trans (by norm_num)
    unfold cv6R
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by norm_num)]
    have := mul_le_mul a12.2 k5 (by positivity) (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  have c3 : |cv3R| ≤ 30 := by
    have a6 := LJ.potB_bounds
    have p6 : (0 : ℝ) ≤ LJ.Pot.B := by linarith [a6.1]
    have k2 : kappa * kappa ≤ 1369 / 100 := by
      have := mul_le_mul k.2 k.2 k0.le (by norm_num : (0 : ℝ) ≤ 37 / 10); linarith
    unfold cv3R
    rw [abs_neg, abs_of_nonneg (by positivity)]
    have := mul_le_mul a6.2 k2 (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have h6 := hE 6 (by omega)
  have h3 := hE 3 (by omega)
  have ex := (Real.exp_pos (-(kappa * y))).le
  unfold VJ
  rw [abs_mul, abs_of_pos k0]
  have t : ∀ c x : ℝ, |c| ≤ 30 → |x| ≤ Real.exp (-(kappa * y)) →
      |c * (kappa ^ l * x)| ≤ 30 * (14 * Real.exp (-(kappa * y))) := by
    intro c x hc hx
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg k0.le l)]
    exact mul_le_mul hc (mul_le_mul kl hx (abs_nonneg _) (by norm_num))
      (mul_nonneg (pow_nonneg k0.le l) (abs_nonneg _)) (by norm_num)
  have h := (abs_add_le _ _).trans (add_le_add (t cv6R _ c6 h6) (t cv3R _ c3 h3))
  have := mul_le_mul k.2 h (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 37 / 10)
  linarith

lemma abs_G2J_le {k : ℕ} (hk : k ≤ 2) {y : ℝ} (hy : 1 ≤ y) :
    |G2J k y| ≤ 30000000 * Real.exp (-2 * y) := by
  have hh : h = 2 / 5 := rfl
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have kb := kappa_bounds
  have p0 : 0 ≤ pth := mul_nonneg Real.pi_pos.le h_pos.le
  have p1 : pth ≤ 126 / 100 := by unfold pth; rw [hh]; linarith
  unfold G2J
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ j ∈ Finset.range (k + 1), |EPJ j y * VJ (k - j) y| ≤
      100000 * 2 * Real.exp (-2 * y) := by
    intro j hj
    have hj' : j ≤ 2 := by have := Finset.mem_range.mp hj; omega
    rw [abs_mul]
    have hE : |EPJ j y| ≤ 2 * Real.exp (pth * y) := by
      unfold EPJ
      rw [abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hfac : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
      refine (div_le_self (pow_nonneg p0 j) hfac).trans ?_
      refine (pow_le_pow_left₀ p0 p1 j).trans ?_
      refine (pow_le_pow_right₀ (by norm_num) hj').trans (by norm_num)
    have hV := abs_VJ_far (l := k - j) (by omega) hy
    refine (mul_le_mul hE hV (abs_nonneg _) (by positivity)).trans ?_
    have e : Real.exp (pth * y) * Real.exp (-(kappa * y)) ≤ Real.exp (-2 * y) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h3 : pth - kappa ≤ -2 := by linarith [kb.1]
      have := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ y)
      nlinarith
    have := mul_le_mul_of_nonneg_left e (show (0 : ℝ) ≤ 200000 by norm_num)
    linarith
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have p := Real.exp_pos (-2 * y)
  have h3 : ((k + 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : k + 1 ≤ 3)
  have := mul_le_mul_of_nonneg_right h3
    (show (0 : ℝ) ≤ 100000 * 2 * Real.exp (-2 * y) by positivity)
  linarith

lemma exp_far {s : ℝ} (hs : 179 / 2 ≤ s) : 30000000 * Real.exp (-2 * s) ≤ 1 / 4000 := by
  have h1 : Real.exp (-2 * s) ≤ Real.exp (-179) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-179) ≤ (2 ^ 250 : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    refine inv_anti₀ (by positivity) ?_
    have e : (2 : ℝ) ^ 250 = Real.exp (250 * Real.log 2) := by
      have : Real.exp ((250 : ℕ) * Real.log 2) = 2 ^ 250 := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      simpa using this.symm
    rw [e]
    refine Real.exp_le_exp.mpr ?_
    have := Real.log_two_lt_d9
    linarith
  have h3 : (30000000 : ℝ) * (2 ^ 250)⁻¹ ≤ 1 / 4000 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ 40 ≤ 2 ^ 250 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith [show (120000000000 : ℝ) ≤ 2 ^ 40 by norm_num]
  have := mul_le_mul_of_nonneg_left (h1.trans h2) (show (0 : ℝ) ≤ 30000000 by norm_num)
  linarith

/-! ### The split into low nodes and the rest -/

noncomputable def lowData (p : CardinalData) : CardinalData := ⟨p.C, p.c₀, p.d₀, trunc 88 p.x⟩

noncomputable def Rsum (p : CardinalData) (co : Coef) : ℝ :=
  ∑ n ∈ Finset.range 139, if n0Nat n ≤ 88 then
    |cR p n co| / (179 / 2 - n0Nat n) ^ 2 + |dR' p n co| / (179 / 2 - n0Nat n) else 0

lemma Rsum_congr (p p' : CardinalData) (co : Coef) (h0 : p.c₀ = p'.c₀) (hd : p.d₀ = p'.d₀) :
    Rsum p co = Rsum p' co := by
  unfold Rsum cR dR'
  rw [h0, hd]

lemma mem_rLow {L : ListD} {p : CardinalData} (r : Rep L p) :
    (rLow L).Mem (1 / 2 - Rsum p L.co - 2 * (1 / 10 ^ 7) / 3) := by
  have hsum : (sumRB (fun k => if n0Nat k ≤ 88 then
      absB (coefC L k) * RB.ofFrac 4 ((179 - 2 * n0Nat k) * (179 - 2 * n0Nat k)) +
      absB (coefD L k) * RB.ofFrac 2 (179 - 2 * n0Nat k) else RB.zero) 139).Mem (Rsum p L.co) := by
    refine mem_sumRB fun n _ => ?_
    split
    · rename_i h
      have h1 : 0 < 179 - 2 * n0Nat n := by omega
      have h2 : 0 < (179 - 2 * n0Nat n) * (179 - 2 * n0Nat n) := Nat.mul_pos h1 h1
      have c4 := RB.mem_ofFrac 4 h2
      have c2 := RB.mem_ofFrac 2 h1
      have e : ((179 - 2 * n0Nat n : ℕ) : ℝ) = 2 * (179 / 2 - n0Nat n) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hpos : (0 : ℝ) < 179 / 2 - n0Nat n := by
        have : (n0Nat n : ℝ) ≤ 88 := by exact_mod_cast h
        linarith
      have h3 := RB.mem_add (RB.mem_mul (mem_absB (mem_coefC r n)) c4)
        (RB.mem_mul (mem_absB (mem_coefD r n)) c2)
      have e2 : |cR p n L.co| / (179 / 2 - (n0Nat n : ℝ)) ^ 2 +
          |dR' p n L.co| / (179 / 2 - (n0Nat n : ℝ)) =
          |cR p n L.co| * (((4 : ℤ) : ℝ) /
              (((179 - 2 * n0Nat n) * (179 - 2 * n0Nat n) : ℕ) : ℝ)) +
          |dR' p n L.co| * (((2 : ℤ) : ℝ) / ((179 - 2 * n0Nat n : ℕ) : ℝ)) := by
        rw [Nat.cast_mul, e]
        have := hpos.ne'
        push_cast
        field_simp
        ring
      rw [e2]; exact h3
    · exact RB.mem_zero
  have hd : ((delta0.mulInt 2).divNat 3).Mem (2 * (1 / 10 ^ 7) / 3) := by
    have h := RB.mem_divNat (k := 3) (by norm_num) (RB.mem_mulInt 2 mem_delta0)
    simpa using h
  exact RB.mem_sub (RB.mem_sub mem_halfR hsum) hd

noncomputable def nhigh (co : Coef) : ℝ :=
  ∑ k ∈ Finset.range 138, if 88 < nodeNat k then
    |(co.c.getD (k + 1) 0 : ℝ) / 2 ^ 80| + |(co.d.getD (k + 1) 0 : ℝ) / 2 ^ 80| else 0

lemma mem_normHigh (co : Coef) : (normHigh co).Mem (nhigh co) := by
  have e : nhigh co = ((normHigh co).mid : ℝ) / 2 ^ 80 := by
    unfold nhigh normHigh
    dsimp only
    rw [sumInt_eq, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hn : n0Nat (k + 1) = nodeNat k := by simp [n0Nat]
    rw [hn]
    split
    · rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80), Int.cast_add,
        Int.cast_natCast, Int.cast_natCast, RB.abs_natAbs_cast, RB.abs_natAbs_cast]
      ring
    · simp
  rw [e]
  unfold RB.Mem
  rw [div_mul_cancel₀ _ (by positivity)]
  have : (normHigh co).rad = 0 := rfl
  simp [this]

lemma trunc_single (M : ℕ) (ni : Node × Bool) (a : ℝ) :
    trunc M (lp.single (E := fun _ : Node × Bool => ℝ) 1 ni a) =
      if ni.1.val ≤ M then lp.single (E := fun _ : Node × Bool => ℝ) 1 ni a else 0 := by
  refine lp.ext (funext fun mi => ?_)
  rw [LJ.trunc_apply]
  unfold LJ.truncFun
  by_cases h : mi = ni
  · subst h
    split_ifs <;> rfl
  · have e : (lp.single (E := fun _ : Node × Bool => ℝ) 1 ni a) mi = 0 := by
      simp [lp.single_apply, Pi.single_apply, h]
    have e0 : (0 : X) mi = 0 := rfl
    have e1 : Pi.single (M := fun _ : Node × Bool => ℝ) ni a mi = 0 := Pi.single_eq_of_ne h _
    split_ifs <;> simp [e, e0, e1]

lemma norm_high_xref (co : Coef) : ‖xref co - trunc 88 (xref co)‖ ≤ nhigh co := by
  have e : xref co - trunc 88 (xref co) = ∑ k ∈ Finset.range 138,
      if 88 < nodeNat k then
        (lp.single (E := fun _ : Node × Bool => ℝ) 1 (node k, false)
            ((co.c.getD (k + 1) 0 : ℝ) / 2 ^ 80) +
          lp.single (E := fun _ : Node × Bool => ℝ) 1 (node k, true)
            ((co.d.getD (k + 1) 0 : ℝ) / 2 ^ 80)) else 0 := by
    unfold xref
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_add, trunc_single, trunc_single]
    have hn : (node k).val = nodeNat k := rfl
    simp only [hn]
    by_cases h : nodeNat k ≤ 88
    · rw [if_pos h, if_pos h, if_neg (by omega), sub_self]
    · rw [if_neg h, if_neg h, if_pos (by omega), add_zero, sub_zero]
  rw [e]
  unfold nhigh
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  split
  · refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [lp.norm_single (by norm_num : (0 : ENNReal) < 1),
      lp.norm_single (by norm_num : (0 : ENNReal) < 1), Real.norm_eq_abs, Real.norm_eq_abs]
  · simp

lemma norm_high (co : Coef) {x : X} (hx : ‖x - xref co‖ ≤ 1 / 10 ^ 7) :
    ‖x - trunc 88 x‖ ≤ nhigh co + 1 / 10 ^ 7 := by
  have e : x - trunc 88 x = (xref co - trunc 88 (xref co)) +
      ((x - xref co) - trunc 88 (x - xref co)) := by
    rw [map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (norm_high_xref co) ?_)
  refine le_trans (LJ.norm_le_of_abs_le (x - xref co) _ (fun ni => ?_)) hx
  have e2 : ((x - xref co) - trunc 88 (x - xref co)) ni =
      (x - xref co) ni - LJ.truncFun 88 (x - xref co) ni := rfl
  rw [e2]
  unfold LJ.truncFun
  split
  · rw [sub_self, abs_zero]; exact abs_nonneg _
  · rw [sub_zero]

lemma abs_cardinalSeries_positive' (w : X) (k : ℕ) (s : ℝ) {B : ℝ} (hw : ‖w‖ ≤ B) :
    |cardinalSeries (positiveData w) k s| ≤ 198 * B * π ^ k := by
  have h := abs_cardinalSeries_le (positiveData w) k s
  have e1 : 25 * |(positiveData w).C| + densityBound *
      (|(positiveData w).c₀| + |(positiveData w).d₀| + ‖(positiveData w).x‖) =
      densityBound * ‖w‖ := by simp [positiveData]
  rw [e1] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact mul_le_mul densityBound_le hw (norm_nonneg _) (by norm_num)

/-- `|Z''|` is bounded by `zBound`. -/
lemma zBound_bound {Lp Lq : ListD} {p q : CardinalData}
    (mq : (bigV Lq).Mem (Vval q Lq.co)) (hq : ‖q.x - xref Lq.co‖ ≤ 1 / 10 ^ 7)
    (hp : ‖p.x - xref Lp.co‖ ≤ 1 / 10 ^ 7) {s t : ℝ} (hs : 179 / 2 ≤ s)
    (ht : |t| ≤ 1 / 4000) :
    |cardinalSeries (positiveData (p.x - trunc 88 p.x)) 2 s + K q 2 s + t| * 2 ^ 80 ≤
      ((zBound Lp Lq).hi : ℝ) := by
  have hw := norm_high Lp.co hp
  have h1 := abs_cardinalSeries_positive' (p.x - trunc 88 p.x) 2 s hw
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have h2 : |K q 2 s| ≤ Vval q Lq.co *
      (29 / 10 * (1173 / 100) ^ 2 * Real.exp (-(1877 / 10000 * (179 / 2)))) := by
    have h := OAI.SharpPlanar.K_bound q 2 hs0
    rcases kernelEnvelope_le 2 (s := s) (t := 179 / 2) hs with h' | h'
    · have hd := OAI.SharpPlanar.densityBound_nonneg
      have h3 : 0 ≤ 25 * |q.C| + densityBound * (|q.c₀| + |q.d₀| + ‖q.x‖) := by positivity
      refine h.trans (mul_le_mul (Vbound hq) (h'.trans (le_of_eq ?_))
        (OAI.SharpPlanar.kernelEnvelope_nonneg _ _) (h3.trans (Vbound hq)))
      congr 2; ring
    · exact absurd h' (by norm_num)
  have hm1 := RB.mem_mul (RB.mem_mulInt 198 (RB.mem_add (mem_normHigh Lp.co) mem_delta0))
    (RB.mem_mul mem_piR mem_piR)
  have hexp : (rbexp (-(kenvR * RB.ofFrac 179 2))).Mem
      (Real.exp (-(1877 / 10000 * (179 / 2)))) := by
    have h := RB.mem_ofFrac 179 (q := 2) (by norm_num)
    exact mem_rbexp (RB.mem_neg (RB.mem_mul mem_kenvR (by simpa using h)))
  have hm2 := RB.mem_mul (RB.mem_mul (RB.mem_mul mq mem_c29) (RB.mem_mul mem_c1173 mem_c1173))
    hexp
  have hm3 : (RB.ofFrac 1 1000).Mem (1 / 1000) := by
    have h := RB.mem_ofFrac 1 (q := 1000) (by norm_num)
    simpa using h
  have hmem := RB.mem_add (RB.mem_add hm1 hm2) hm3
  unfold zBound
  refine abs_le_hi hmem ?_
  have e198 : ((198 : ℤ) : ℝ) = 198 := by norm_num
  rw [e198]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_))
    (ht.trans (by norm_num)))
  · refine h1.trans (le_of_eq ?_); ring
  · refine h2.trans (le_of_eq ?_); ring

section env

variable {q : Quad} {r : Coef × Coef} (ok : EnvOk q r)

/-- The low part has a double zero at the nodes beyond `88`. -/
lemma low_node (p : CardinalData) (n : Node) (hn : 88 < n.val) :
    cardinalSeries (lowData p) 0 n.val = 0 ∧ cardinalSeries (lowData p) 1 n.val = 0 := by
  have hz : ∀ i : Bool, (lowData p).x (n, i) = 0 := by
    intro i
    change LJ.truncFun 88 p.x (n, i) = 0
    unfold LJ.truncFun
    rw [if_neg (by simp; omega)]
  obtain ⟨h0, h1⟩ := OAI.SharpPlanar.cardinal_jets (lowData p) n
  rw [OAI.SharpPlanar.cardinal_eq_cardinalSeries] at h0
  rw [(OAI.SharpPlanar.cardinal_hasDerivAt (lowData p) n.val).deriv] at h1
  rw [h0, h1, hz, hz]
  simp

/-- For `s` off the nodes the low part is `P(s) R(s)`. -/
lemma low_factor (p : CardinalData) (co : Coef) {s : ℝ} (hs : 179 / 2 ≤ s) :
    cardinalSeries (lowData p) 0 s = P s * (p.C + p.c₀ / s ^ 2 + p.d₀ / s +
      ∑' n : Node, ((lowData p).x (n, false) / (s - n.val) ^ 2 +
        (lowData p).x (n, true) / (s - n.val))) := by
  have hb : ∀ n : ℕ, n % 12 ∈ residues → s ≠ n →
      basisMoment false n 0 s = P s / (s - n) ^ 2 ∧ basisMoment true n 0 s = P s / (s - n) := by
    intro n hn hne
    rw [OAI.SharpPlanar.basisMoment_zero, OAI.SharpPlanar.basisMoment_zero]
    exact OAI.SharpPlanar.folded_basis_quotients n hn s hne
  have h0 := hb 0 (by decide) (by push_cast; linarith)
  simp only [Nat.cast_zero, sub_zero] at h0
  unfold cardinalSeries
  rw [OAI.SharpPlanar.Pmoment_zero, h0.1, h0.2]
  have e : (∑' n : Node, ((lowData p).x (n, false) * basisMoment false n.val 0 s +
        (lowData p).x (n, true) * basisMoment true n.val 0 s)) =
      P s * ∑' n : Node, ((lowData p).x (n, false) / (s - n.val) ^ 2 +
        (lowData p).x (n, true) / (s - n.val)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    by_cases hn : n.val ≤ 88
    · have hne : s ≠ (n.val : ℝ) := by
        have : (n.val : ℝ) ≤ 88 := by exact_mod_cast hn
        intro h; linarith
      obtain ⟨b0, b1⟩ := hb n.val n.property.2 hne
      rw [b0, b1]; ring
    · have hz : ∀ i : Bool, (lowData p).x (n, i) = 0 := by
        intro i
        change LJ.truncFun 88 p.x (n, i) = 0
        unfold LJ.truncFun
        rw [if_neg (by simpa using hn)]
      rw [hz, hz]; simp
  rw [e]
  have hC : (lowData p).C = p.C := rfl
  have hc1 : (lowData p).c₀ = p.c₀ := rfl
  have hd1 : (lowData p).d₀ = p.d₀ := rfl
  rw [hC, hc1, hd1]
  ring

/-- `|R - C| ≤ Rsum + 2Δ/3`. -/
lemma low_sum_bound {p : CardinalData} {co : Coef} (hx : ‖p.x - xref co‖ ≤ 1 / 10 ^ 7)
    {s : ℝ} (hs : 179 / 2 ≤ s) :
    |p.c₀ / s ^ 2 + p.d₀ / s + ∑' n : Node, ((lowData p).x (n, false) / (s - n.val) ^ 2 +
      (lowData p).x (n, true) / (s - n.val))| ≤ Rsum p co + 2 * (1 / 10 ^ 7) / 3 := by
  set f : Node → ℝ := fun n => (lowData p).x (n, false) / (s - n.val) ^ 2 +
    (lowData p).x (n, true) / (s - n.val) with hf
  have hzero : ∀ n : Node, 88 < n.val → f n = 0 := by
    intro n hn
    have hz : ∀ i : Bool, (lowData p).x (n, i) = 0 := by
      intro i
      change LJ.truncFun 88 p.x (n, i) = 0
      unfold LJ.truncFun
      rw [if_neg (by simp; omega)]
    rw [hf]; dsimp only; rw [hz, hz]; simp
  have h45 : nodeNat 44 = 88 := by decide
  have hlt : ∀ k < 45, nodeNat k ≤ 88 := by
    intro k hk
    have := nodeNat_mono.monotone (show k ≤ 44 by omega)
    omega
  have hinj : Function.Injective node := fun a c hac =>
    nodeNat_inj (congrArg Subtype.val hac)
  have htsum : (∑' n : Node, f n) = ∑ k ∈ Finset.range 45, f (node k) := by
    rw [← Finset.sum_image (fun a _ c _ hac => hinj hac)]
    refine tsum_eq_sum fun n hn => ?_
    by_contra hne
    have hle : n.val ≤ 88 := by
      by_contra hc
      exact hne (hzero n (by omega))
    obtain ⟨k, hk⟩ := exists_nodeNat n.property.1 n.property.2
    refine hn (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, Subtype.ext hk⟩)
    by_contra hc
    have := nodeNat_mono.monotone (show 45 ≤ k by omega)
    have h46 : nodeNat 45 = 91 := by decide
    omega
  -- the reference part
  have hsplit : Rsum p co = |p.c₀| / (179 / 2) ^ 2 + |p.d₀| / (179 / 2) +
      ∑ k ∈ Finset.range 45,
        (|(co.c.getD (k + 1) 0 : ℝ) / 2 ^ 80| / (179 / 2 - (nodeNat k : ℝ)) ^ 2 +
          |(co.d.getD (k + 1) 0 : ℝ) / 2 ^ 80| / (179 / 2 - (nodeNat k : ℝ))) := by
    unfold Rsum
    rw [Finset.sum_range_succ' _ 138, add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · have h00 : n0Nat 0 = 0 := rfl
      have hcr : cR p 0 co = p.c₀ := if_pos rfl
      have hdr : dR' p 0 co = p.d₀ := if_pos rfl
      rw [h00, if_pos (by norm_num : (0 : ℕ) ≤ 88), hcr, hdr, Nat.cast_zero, sub_zero]
    · have e : ∑ k ∈ Finset.range 138, (if n0Nat (k + 1) ≤ 88 then
          |cR p (k + 1) co| / (179 / 2 - n0Nat (k + 1)) ^ 2 +
            |dR' p (k + 1) co| / (179 / 2 - n0Nat (k + 1)) else 0) =
          ∑ k ∈ Finset.range 45, (if n0Nat (k + 1) ≤ 88 then
          |cR p (k + 1) co| / (179 / 2 - n0Nat (k + 1)) ^ 2 +
            |dR' p (k + 1) co| / (179 / 2 - n0Nat (k + 1)) else 0) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by norm_num)) fun k _ hk => ?_
        rw [if_neg]
        have hk' : 45 ≤ k := by simpa using hk
        have := nodeNat_mono.monotone hk'
        have h46 : nodeNat 45 = 91 := by decide
        have hn : n0Nat (k + 1) = nodeNat k := by simp [n0Nat]
        omega
      rw [e]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hn : n0Nat (k + 1) = nodeNat k := by simp [n0Nat]
      rw [hn, if_pos (hlt k (Finset.mem_range.mp hk))]
      simp [cR, dR']
  have hs0 : 0 < s := by linarith
  have h0 : |p.c₀ / s ^ 2| ≤ |p.c₀| / (179 / 2) ^ 2 := by
    rw [abs_div, abs_of_pos (pow_pos hs0 2)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) hs 2)
  have h1 : |p.d₀ / s| ≤ |p.d₀| / (179 / 2) := by
    rw [abs_div, abs_of_pos hs0]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hs
  -- termwise
  set e : X := p.x - xref co with he
  have hterm : ∀ k ∈ Finset.range 45, |f (node k)| ≤
      (|(co.c.getD (k + 1) 0 : ℝ) / 2 ^ 80| / (179 / 2 - (nodeNat k : ℝ)) ^ 2 +
        |(co.d.getD (k + 1) 0 : ℝ) / 2 ^ 80| / (179 / 2 - (nodeNat k : ℝ))) +
      2 / 3 * (|e (node k, false)| + |e (node k, true)|) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hn := hlt k hk'
    have hnr : (nodeNat k : ℝ) ≤ 88 := by exact_mod_cast hn
    have hnv : (node k).val = nodeNat k := rfl
    have hx0 : ∀ i : Bool, (lowData p).x (node k, i) = p.x (node k, i) := by
      intro i
      change LJ.truncFun 88 p.x (node k, i) = p.x (node k, i)
      unfold LJ.truncFun
      rw [if_pos (by rw [hnv]; exact hn)]
    have hxr : ∀ i : Bool, xref co (node k, i) =
        (if i then (co.d.getD (k + 1) 0 : ℝ) else (co.c.getD (k + 1) 0 : ℝ)) / 2 ^ 80 := by
      intro i
      unfold xref
      rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · cases i <;> simp [lp.coeFn_add, lp.single_apply, Pi.single_apply, Prod.ext_iff]
      · intro j _ hj
        have hne : node k ≠ node j := fun h => hj (hinj h).symm
        cases i <;> simp [lp.coeFn_add, lp.single_apply, Pi.single_apply, Prod.ext_iff, hne]
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega : k < 138)) h
    have hsplitx : ∀ i : Bool, |p.x (node k, i)| ≤ |xref co (node k, i)| + |e (node k, i)| := by
      intro i
      have h : p.x (node k, i) = xref co (node k, i) + e (node k, i) := by
        rw [he, lp.coeFn_sub, Pi.sub_apply]; ring
      rw [h]; exact abs_add_le _ _
    have a0 := hsplitx false
    have a1 := hsplitx true
    rw [hxr] at a0 a1
    simp only [Bool.false_eq_true, if_false, if_true] at a0 a1
    have hd : 3 / 2 ≤ s - nodeNat k := by linarith
    have hd' : (0 : ℝ) < 179 / 2 - nodeNat k := by linarith
    have hle : 179 / 2 - (nodeNat k : ℝ) ≤ s - nodeNat k := by linarith
    have hsn : (0 : ℝ) < s - nodeNat k := by linarith
    rw [hf]; dsimp only
    rw [hx0, hx0, hnv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos (pow_pos hsn 2), abs_of_pos hsn]
    have t0 : |p.x (node k, false)| / (s - nodeNat k) ^ 2 ≤
        |(co.c.getD (k + 1) 0 : ℝ) / 2 ^ 80| / (179 / 2 - nodeNat k) ^ 2 +
          2 / 3 * |e (node k, false)| := by
      refine (div_le_div_of_nonneg_right a0 (pow_pos hsn 2).le).trans ?_
      rw [add_div]
      refine add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hd' 2)
        (pow_le_pow_left₀ hd'.le hle 2)) ?_
      rw [div_le_iff₀ (pow_pos hsn 2)]
      have h94 : (3 / 2 : ℝ) ^ 2 ≤ (s - nodeNat k) ^ 2 := pow_le_pow_left₀ (by norm_num) hd 2
      have := mul_le_mul_of_nonneg_left h94 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)
        (abs_nonneg (e (node k, false))))
      have p0 := abs_nonneg (e (node k, false))
      nlinarith
    have t1 : |p.x (node k, true)| / (s - nodeNat k) ≤
        |(co.d.getD (k + 1) 0 : ℝ) / 2 ^ 80| / (179 / 2 - nodeNat k) +
          2 / 3 * |e (node k, true)| := by
      refine (div_le_div_of_nonneg_right a1 hsn.le).trans ?_
      rw [add_div]
      refine add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hd' hle) ?_
      rw [div_le_iff₀ hsn]
      have := mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)
        (abs_nonneg (e (node k, true))))
      linarith
    linarith
  have hE : ∑ k ∈ Finset.range 45, (|e (node k, false)| + |e (node k, true)|) ≤ 1 / 10 ^ 7 := by
    refine le_trans ?_ hx
    rw [OAI.SharpPlanar.X_norm e]
    rw [← Finset.sum_image (g := node) (f := fun n => |e (n, false)| + |e (n, true)|)
      (fun a _ c _ hac => hinj hac)]
    exact (OAI.SharpPlanar.X_summable_pairs e).sum_le_tsum _
      (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
  refine (abs_add_le _ _).trans ?_
  have hsumf : |∑' n : Node, f n| ≤
      (∑ k ∈ Finset.range 45,
        (|(co.c.getD (k + 1) 0 : ℝ) / 2 ^ 80| / (179 / 2 - (nodeNat k : ℝ)) ^ 2 +
          |(co.d.getD (k + 1) 0 : ℝ) / 2 ^ 80| / (179 / 2 - (nodeNat k : ℝ)))) +
        2 / 3 * (1 / 10 ^ 7) := by
    rw [htsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hE (by norm_num))
  rw [hsplit]
  refine le_trans (add_le_add ((abs_add_le _ _).trans (add_le_add h0 h1)) hsumf) (le_of_eq ?_)
  ring

/-- `Z = F ± (low part)` as a jet. -/
noncomputable def Zj (side : ℕ) (x1 x2 : X) (k : ℕ) (s : ℝ) : ℝ :=
  if side = 0 then
    T1J k s - HJ (positiveData (x1 - trunc 88 x1)) (data2 x2) k s
  else HJ (positiveData (x2 - trunc 88 x2)) (data1 x1) k s + G2J k s

lemma isJet_Zj (side : ℕ) (x1 x2 : X) : IsJet (Zj side x1 x2) := by
  unfold Zj
  split
  · exact isJet_T1J.sub (isJet_HJ _ _)
  · exact (isJet_HJ _ _).add isJet_G2J

lemma HJ_split (p p' : CardinalData) (k : ℕ) (s : ℝ) :
    HJ p p' k s = HJ (lowData p) p' k s - cardinalSeries (lowData p) k s / (k.factorial : ℝ) +
      cardinalSeries (lowData p) k s / (k.factorial : ℝ) +
      cardinalSeries (positiveData (p.x - trunc 88 p.x)) k s / (k.factorial : ℝ) := by
  have h := cardinalSeries_sub p (lowData p) rfl rfl rfl k s
  have e : (lowData p).x = trunc 88 p.x := rfl
  rw [e] at h
  unfold HJ Hex
  rw [← h, one_pow]
  ring

lemma HJ_eq_low (p p' : CardinalData) (k : ℕ) (s : ℝ) :
    HJ p p' k s = cardinalSeries (lowData p) k s / (k.factorial : ℝ) +
      HJ (positiveData (p.x - trunc 88 p.x)) p' k s := by
  have h := cardinalSeries_sub p (lowData p) rfl rfl rfl k s
  have e : (lowData p).x = trunc 88 p.x := rfl
  rw [e] at h
  unfold HJ Hex
  rw [← h, one_pow]
  ring

lemma Fs_eq_Zj0 (x1 x2 : X) (k : ℕ) (s : ℝ) :
    Fs 0 x1 x2 k s = Zj 0 x1 x2 k s - cardinalSeries (lowData (data1 x1)) k s / (k.factorial : ℝ) := by
  unfold Fs Zj
  rw [if_pos rfl, if_pos rfl, HJ_eq_low (data1 x1)]
  have : (data1 x1).x = x1 := rfl
  rw [this]; ring

lemma Fs_eq_Zj1 (x1 x2 : X) (k : ℕ) (s : ℝ) :
    Fs 1 x1 x2 k s = Zj 1 x1 x2 k s + cardinalSeries (lowData (data2 x2)) k s / (k.factorial : ℝ) := by
  unfold Fs Zj
  rw [if_neg one_ne_zero, if_neg one_ne_zero, HJ_eq_low (data2 x2)]
  have : (data2 x2).x = x2 := rfl
  rw [this]; ring

lemma HJ_two (p p' : CardinalData) (s : ℝ) :
    HJ p p' 2 s = (cardinalSeries p 2 s + K p' 2 s) / 2 := by
  unfold HJ Hex
  rw [one_pow, mul_one]
  norm_num [Nat.factorial]

set_option maxHeartbeats 1000000 in
include ok in
lemma Zj_two_le (hc : checkTailCore r = true) {x1 x2 : X} (hx : Close r x1 x2) (side : ℕ) {s : ℝ}
    (hs : 179 / 2 ≤ s) : |Zj side x1 x2 2 s| ≤ 1 / 8 := by
  unfold checkTailCore at hc
  dsimp only at hc
  simp only [Bool.and_eq_true, decide_eq_true_iff] at hc
  obtain ⟨⟨⟨_, _⟩, hz1⟩, hz2⟩ := hc
  have hs1 : 1 ≤ s := by linarith
  have fin : ∀ (B : RB) (v : ℝ), B.hi < unit / 4 → |v| * 2 ^ 80 ≤ (B.hi : ℝ) → |v / 2| ≤ 1 / 8 := by
    intro B v hB hv
    have h1 : (B.hi : ℝ) ≤ 2 ^ 80 / 4 := by
      have h2 : B.hi ≤ unit / 4 := le_of_lt hB
      have h3 : ((B.hi : ℤ) : ℝ) ≤ (((unit / 4 : ℤ)) : ℝ) := by exact_mod_cast h2
      have h4 := ediv_bounds unit 4 (by norm_num)
      rw [unit_cast] at h4
      have e4 : (((4 : ℤ)) : ℝ) = 4 := by norm_num
      rw [e4] at h4
      linarith [h4.1]
    have h5 : |v| ≤ 1 / 4 := by
      have := hv.trans h1
      have p : (0 : ℝ) < 2 ^ 80 := by positivity
      exact le_of_mul_le_mul_right (this.trans_eq (by ring)) p
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have m1 : (bigV (list1 r.1)).Mem (Vval (data1 x1) (list1 r.1).co) := by
    have h := mem_bigV (rep1 r.1)
    exact h
  have m2 : (bigV (list2 r.2)).Mem (Vval (data2 x2) (list2 r.2).co) := by
    have h := mem_bigV (rep2 r.2)
    exact h
  have far := exp_far hs
  unfold Zj
  split
  · have ht : |-(2 * T1J 2 s)| ≤ 1 / 4000 * 2 := by
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      exact mul_le_mul_of_nonneg_right ((abs_T1J_le le_rfl hs1).trans far) (by norm_num)
    have ht' : |-(T1J 2 s)| ≤ 1 / 4000 := by
      rw [abs_neg]; exact (abs_T1J_le le_rfl hs1).trans far
    have hb := zBound_bound (Lp := list1 r.1) (Lq := list2 r.2) (p := data1 x1) (q := data2 x2)
      m2 hx.2 hx.1 hs (t := -(2 * T1J 2 s)) (by
        rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 := abs_T1J_le le_rfl hs1
        have h2 : 30000000 * Real.exp (-2 * s) ≤ 1 / 8000 := by
          have h3 : Real.exp (-2 * s) ≤ Real.exp (-179) := Real.exp_le_exp.mpr (by linarith)
          have h4 := exp_far (le_refl (179 / 2 : ℝ))
          have e : -2 * (179 / 2 : ℝ) = -179 := by ring
          rw [e] at h4
          have h5 : (30000000 : ℝ) * Real.exp (-179) ≤ 1 / 8000 := by
            have h6 : Real.exp (-179) ≤ (2 ^ 250 : ℝ)⁻¹ := by
              rw [Real.exp_neg]
              refine inv_anti₀ (by positivity) ?_
              have e7 : (2 : ℝ) ^ 250 = Real.exp (250 * Real.log 2) := by
                have : Real.exp ((250 : ℕ) * Real.log 2) = 2 ^ 250 := by
                  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
                simpa using this.symm
              rw [e7]
              refine Real.exp_le_exp.mpr ?_
              have := Real.log_two_lt_d9
              linarith
            have h8 : (30000000 : ℝ) * (2 ^ 250)⁻¹ ≤ 1 / 8000 := by
              rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
              have : (2 : ℝ) ^ 40 ≤ 2 ^ 250 := pow_le_pow_right₀ (by norm_num) (by norm_num)
              linarith [show (240000000000 : ℝ) ≤ 2 ^ 40 by norm_num]
            exact (mul_le_mul_of_nonneg_left h6 (by norm_num)).trans h8
          linarith
        linarith)
    have hp1 : (data1 x1).x = x1 := rfl
    rw [hp1] at hb
    have e : T1J 2 s - HJ (positiveData (x1 - trunc 88 x1)) (data2 x2) 2 s =
        -((cardinalSeries (positiveData (x1 - trunc 88 x1)) 2 s + K (data2 x2) 2 s +
          -(2 * T1J 2 s)) / 2) := by
      rw [HJ_two]; ring
    rw [e, abs_neg]
    exact fin _ _ hz1 hb
  · have hb := zBound_bound (Lp := list2 r.2) (Lq := list1 r.1) (p := data2 x2) (q := data1 x1)
      m1 hx.1 hx.2 hs (t := 2 * G2J 2 s) (by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 := abs_G2J_le le_rfl hs1
        have h2 : 30000000 * Real.exp (-2 * s) ≤ 1 / 8000 := by
          have h3 : Real.exp (-2 * s) ≤ Real.exp (-179) := Real.exp_le_exp.mpr (by linarith)
          have h6 : Real.exp (-179) ≤ (2 ^ 250 : ℝ)⁻¹ := by
            rw [Real.exp_neg]
            refine inv_anti₀ (by positivity) ?_
            have e7 : (2 : ℝ) ^ 250 = Real.exp (250 * Real.log 2) := by
              have : Real.exp ((250 : ℕ) * Real.log 2) = 2 ^ 250 := by
                rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
              simpa using this.symm
            rw [e7]
            refine Real.exp_le_exp.mpr ?_
            have := Real.log_two_lt_d9
            linarith
          have h8 : (30000000 : ℝ) * (2 ^ 250)⁻¹ ≤ 1 / 8000 := by
            rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
            have : (2 : ℝ) ^ 40 ≤ 2 ^ 250 := pow_le_pow_right₀ (by norm_num) (by norm_num)
            linarith [show (240000000000 : ℝ) ≤ 2 ^ 40 by norm_num]
          exact (mul_le_mul_of_nonneg_left (h3.trans h6) (by norm_num)).trans h8
        linarith)
    have hp2 : (data2 x2).x = x2 := rfl
    rw [hp2] at hb
    have e : HJ (positiveData (x2 - trunc 88 x2)) (data1 x1) 2 s + G2J 2 s =
        (cardinalSeries (positiveData (x2 - trunc 88 x2)) 2 s + K (data1 x1) 2 s +
          2 * G2J 2 s) / 2 := by
      rw [HJ_two]; ring
    rw [e]
    exact fin _ _ hz2 hb

set_option maxHeartbeats 1000000 in
include ok in
/-- Positivity for `s ≥ 89.5`. -/
lemma far_pos (hp : checkPCore (mkEnv q r).X = true) (hc : checkTailCore r = true)
    {x1 x2 : X} (hx : Close r x1 x2) (hsys : sys (x1, x2) = rhs) (side : ℕ)
    (hside : side = 0 ∨ side = 1) {s : ℝ} (hs : 179 / 2 ≤ s) (hne : ∀ n : Node, s ≠ (n.val : ℝ)) :
    0 < Fs side x1 x2 0 s := by
  rw [mkEnv_X] at hp
  obtain ⟨m, h91, hres, habs, hbar⟩ := barrier ok.ctx hp hs
  set n : Node := ⟨m, by omega, hres⟩ with hn
  have hmn : (n.val : ℝ) = (m : ℝ) := rfl
  have hsm : s ≠ (m : ℝ) := hne n
  have hm91 : (91 : ℝ) ≤ m := by exact_mod_cast h91
  -- Taylor expansion of `Z` at the node
  have hnode := Fs_node hsys side n
  rw [hmn] at hnode
  have hlow : ∀ p : CardinalData, cardinalSeries (lowData p) 0 m = 0 ∧
      cardinalSeries (lowData p) 1 m = 0 := by
    intro p
    have h := low_node p n (by change 88 < m; omega)
    rwa [hmn] at h
  have hZ0 : Zj side x1 x2 0 m = 0 ∧ Zj side x1 x2 1 m = 0 := by
    rcases hside with h | h <;> subst h
    · have a := Fs_eq_Zj0 x1 x2 0 (m : ℝ)
      have c := Fs_eq_Zj0 x1 x2 1 (m : ℝ)
      rw [hnode.1, (hlow _).1, zero_div, sub_zero] at a
      rw [hnode.2, (hlow _).2, zero_div, sub_zero] at c
      exact ⟨a.symm, c.symm⟩
    · have a := Fs_eq_Zj1 x1 x2 0 (m : ℝ)
      have c := Fs_eq_Zj1 x1 x2 1 (m : ℝ)
      rw [hnode.1, (hlow _).1, zero_div, add_zero] at a
      rw [hnode.2, (hlow _).2, zero_div, add_zero] at c
      exact ⟨a.symm, c.symm⟩
  set σ := (s - m) / (3 / 2) with hσd
  have hsσ : s = m + 3 / 2 * σ := by rw [hσd]; ring
  have hσ : |σ| ≤ 1 := by
    rw [hσd, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), div_le_one (by norm_num)]
    exact habs
  have hB : ∀ y ∈ Icc ((m : ℝ) - 3 / 2) (m + 3 / 2),
      |Zj side x1 x2 2 y| * (3 / 2) ^ 2 ≤ 1 / 8 * (3 / 2) ^ 2 := by
    intro y hy
    refine mul_le_mul_of_nonneg_right (Zj_two_le ok hc hx side ?_) (by positivity)
    linarith [hy.1]
  have hT := taylor_bound (isJet_Zj side x1 x2) (by norm_num : (0 : ℝ) < 3 / 2)
    (by linarith : (3 / 2 : ℝ) < m) 2 hB hσ
  rw [Finset.sum_range_succ, Finset.sum_range_one, hZ0.1, hZ0.2, ← hsσ] at hT
  have hZs : |Zj side x1 x2 0 s| ≤ (s - m) ^ 2 / 8 := by
    have e : 1 / 8 * (3 / 2) ^ 2 * |σ| ^ 2 = (s - m) ^ 2 / 8 := by
      rw [sq_abs, hσd]; ring
    rw [e] at hT
    simpa using hT
  -- the low part
  have hsq : 0 < (s - m) ^ 2 := by
    have : s - m ≠ 0 := sub_ne_zero.mpr hsm
    positivity
  have hP0 : 0 ≤ P s := by
    have := hbar
    linarith
  unfold checkTailCore at hc
  dsimp only at hc
  simp only [Bool.and_eq_true, decide_eq_true_iff] at hc
  obtain ⟨⟨⟨hr1, hr2⟩, _⟩, _⟩ := hc
  have third : ∀ (L : ListD) (p : CardinalData), Rep L p → unit / 3 < (rLow L).lo →
      (1 / 3 : ℝ) - 1 / 10 ^ 20 ≤ 1 / 2 - Rsum p L.co - 2 * (1 / 10 ^ 7) / 3 := by
    intro L p rp hr
    have h1 := RB.lo_le (mem_rLow rp)
    have h2 : (((unit / 3 : ℤ)) : ℝ) ≤ (((rLow L).lo : ℤ) : ℝ) := by
      exact_mod_cast le_of_lt hr
    have h3 := ediv_bounds unit 3 (by norm_num)
    rw [unit_cast] at h3
    have e3 : (((3 : ℤ)) : ℝ) = 3 := by norm_num
    rw [e3] at h3
    have h4 := h2.trans h1
    have p80 : (0 : ℝ) < 2 ^ 80 := by positivity
    refine le_of_mul_le_mul_right ?_ p80
    have h5 : (1 : ℝ) ≤ 2 ^ 80 / 10 ^ 20 := by norm_num
    have e6 : ((1 / 3 : ℝ) - 1 / 10 ^ 20) * 2 ^ 80 = 2 ^ 80 / 3 - 2 ^ 80 / 10 ^ 20 := by ring
    rw [e6]
    linarith [h3.2]
  have hR : ∀ (p : CardinalData) (co : Coef), ‖p.x - xref co‖ ≤ 1 / 10 ^ 7 →
      (1 / 3 : ℝ) - 1 / 10 ^ 20 ≤ 1 / 2 - Rsum p co - 2 * (1 / 10 ^ 7) / 3 →
      ∃ R : ℝ, |R| ≤ 1 / 2 - (1 / 3 - 1 / 10 ^ 20) ∧ cardinalSeries (lowData p) 0 s = P s * (p.C + R) := by
    intro p co hpx hr
    refine ⟨p.c₀ / s ^ 2 + p.d₀ / s + ∑' n : Node, ((lowData p).x (n, false) / (s - n.val) ^ 2 +
      (lowData p).x (n, true) / (s - n.val)), ?_, ?_⟩
    · have h := low_sum_bound hpx hs
      linarith
    · rw [low_factor p co hs, add_assoc p.C, add_assoc p.C]
  rcases hside with h | h <;> subst h
  · have a := Fs_eq_Zj0 x1 x2 0 s
    rw [Nat.factorial_zero, Nat.cast_one, div_one] at a
    have t1 := third _ _ (rep1 r.1) hr1
    rw [Rsum_congr (data1 (xref r.1)) (data1 x1) (list1 r.1).co rfl rfl] at t1
    obtain ⟨R, hRb, hRe⟩ := hR (data1 x1) r.1 hx.1 t1
    have hC : (data1 x1).C = -1 / 2 := rfl
    rw [a, hRe, hC]
    have h1 := (abs_le.mp hZs).1
    have h2 := (abs_le.mp hRb).2
    have h3 : 1 / 3 - 1 / 10 ^ 20 ≤ -(-1 / 2 + R) := by linarith
    have h4 := mul_le_mul hbar h3 (by norm_num) hP0
    linarith
  · have a := Fs_eq_Zj1 x1 x2 0 s
    rw [Nat.factorial_zero, Nat.cast_one, div_one] at a
    have t2 := third _ _ (rep2 r.2) hr2
    rw [Rsum_congr (data2 (xref r.2)) (data2 x2) (list2 r.2).co rfl rfl] at t2
    obtain ⟨R, hRb, hRe⟩ := hR (data2 x2) r.2 hx.2 t2
    have hC : (data2 x2).C = 1 / 2 := rfl
    rw [a, hRe, hC]
    have h1 := (abs_le.mp hZs).1
    have h2 := (abs_le.mp hRb).1
    have h3 : 1 / 3 - 1 / 10 ^ 20 ≤ 1 / 2 + R := by linarith
    have h4 := mul_le_mul hbar h3 (by norm_num) hP0
    linarith

end env

end LJCheck
