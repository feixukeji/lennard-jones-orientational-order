import LJ.Num.Delta
import LJCheck.Local

/-!
# Quantitative cell bounds, and the constants (N1), (N2)

The quantitative versions of the cell criteria follow from the positivity criteria applied to
the jet minus a constant, or minus a multiple of `(x - c)²`.
-/

open Set
open scoped Real

namespace LJCheck

open OAI.SharpPlanar (h Node X residues)
open LJ (data1 data2 Hf T1 T2 VS sys rhs)

/-! ### General jets -/

/-- Replace the `j`-th ball by its translate by `-M`. -/
def shiftArr (a : Array RB) (K j : ℕ) (M : ℤ) : Array RB :=
  memo K fun k => if k = j then ⟨(aget a k).mid - M, (aget a k).rad⟩ else aget a k

lemma aget_shiftArr (a : Array RB) {K j k : ℕ} (M : ℤ) (hk : k < K) :
    aget (shiftArr a K j M) k =
      if k = j then ⟨(aget a k).mid - M, (aget a k).rad⟩ else aget a k := by
  unfold shiftArr; rw [aget_memo _ hk]

lemma mem_shift {a : RB} {α : ℝ} (M : ℤ) (h : a.Mem α) :
    (⟨a.mid - M, a.rad⟩ : RB).Mem (α - M / 2 ^ 80) := by
  unfold RB.Mem at h ⊢
  have e : (α - (M : ℝ) / 2 ^ 80) * 2 ^ 80 - ((a.mid - M : ℤ) : ℝ) = α * 2 ^ 80 - a.mid := by
    rw [sub_mul, div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ 80 ≠ 0)]; push_cast; ring
  rw [e]; exact h

theorem le_of_lbVal {F : ℕ → ℝ → ℝ} (hF : IsJet F) {c ρ : ℝ} (hρ : 0 < ρ) (hc : ρ < c)
    {a err B K} (hK : 0 < K) (h : CellData F c ρ a err B K) {M : ℤ} (hlb : M < lbVal a err B K)
    {x : ℝ} (hx : x ∈ Icc (c - ρ) (c + ρ)) : (M : ℝ) / 2 ^ 80 < F 0 x := by
  set G : ℕ → ℝ → ℝ := fun k x => if k = 0 then F 0 x - (M : ℝ) / 2 ^ 80 else F k x with hG
  have hGj : IsJet G := by
    intro k y hy
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have := (hF 0 y hy).sub_const ((M : ℝ) / 2 ^ 80)
      simpa [hG] using this
    · have := hF k y hy
      have h0 : k ≠ 0 := by omega
      simpa [hG, h0] using this
  have hcell : CellData G c ρ (shiftArr a K 0 M) err B K := by
    refine ⟨fun k hk => ?_, fun y hy => ?_⟩
    · obtain ⟨α, hα, he⟩ := h.coeff k hk
      rw [aget_shiftArr a M hk]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · refine ⟨α - M / 2 ^ 80, by simpa using mem_shift M hα, ?_⟩
        have e : G 0 c * ρ ^ 0 - (α - M / 2 ^ 80) = F 0 c * ρ ^ 0 - α := by simp [hG]
        rw [e]; exact he
      · have h0 : k ≠ 0 := by omega
        refine ⟨α, by simpa [h0] using hα, ?_⟩
        simpa [hG, h0] using he
    · have h0 : K ≠ 0 := by omega
      simpa [hG, h0] using h.rem y hy
  have hpos : 0 < lbVal (shiftArr a K 0 M) err B K := by
    have e : lbVal (shiftArr a K 0 M) err B K = lbVal a err B K - M := by
      unfold lbVal
      have h1 : sumInt (fun k => (aget (shiftArr a K 0 M) (k + 1)).absHi + aget err (k + 1)) (K - 1) =
          sumInt (fun k => (aget a (k + 1)).absHi + aget err (k + 1)) (K - 1) := by
        rw [sumInt_eq, sumInt_eq]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [aget_shiftArr a M (by have := Finset.mem_range.mp hk; omega), if_neg (by omega)]
      rw [h1, aget_shiftArr a M hK, if_pos rfl]
      unfold RB.lo
      ring
    rw [e]; omega
  have := pos_of_lbVal hGj hρ hc hK hcell hpos hx
  simp only [hG, if_true] at this
  linarith

/-- The jet of `(x - c)²`. -/
noncomputable def sqJet (c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  match k with
  | 0 => (x - c) ^ 2
  | 1 => 2 * (x - c)
  | 2 => 1
  | _ => 0

lemma isJet_sqJet (c : ℝ) : IsJet (sqJet c) := by
  intro k x _
  have h1 := (hasDerivAt_id x).sub_const c
  match k with
  | 0 =>
    have := h1.pow 2
    refine (this.congr_deriv ?_)
    simp [sqJet]
  | 1 =>
    refine ((h1.const_mul 2).congr_deriv ?_)
    simp [sqJet]; norm_num
  | 2 => exact (hasDerivAt_const x (1 : ℝ)).congr_deriv (by simp [sqJet])
  | k + 3 => exact (hasDerivAt_const x (0 : ℝ)).congr_deriv (by simp [sqJet])

theorem le_of_lbSecond {F : ℕ → ℝ → ℝ} (hF : IsJet F) {c ρ : ℝ} (hρ : 0 < ρ) (hc : ρ < c)
    {a err B K} (hK : 3 ≤ K) (h : CellData F c ρ a err B K) {M : ℤ}
    (hlb : 2 * M < lbSecond a err B K) (h0 : F 0 c = 0) (h1 : F 1 c = 0) {x : ℝ}
    (hx : x ∈ Icc (c - ρ) (c + ρ)) : (M : ℝ) / 2 ^ 80 / ρ ^ 2 * (x - c) ^ 2 ≤ F 0 x := by
  set μ : ℝ := (M : ℝ) / 2 ^ 80 / ρ ^ 2 with hμ
  have hμρ : μ * ρ ^ 2 = (M : ℝ) / 2 ^ 80 := by rw [hμ]; field_simp
  set G : ℕ → ℝ → ℝ := fun k x => F k x - μ * sqJet c k x with hG
  have hGj : IsJet G := hF.sub ((isJet_sqJet c).const_mul μ)
  have hcell : CellData G c ρ (shiftArr a K 2 M) err B K := by
    refine ⟨fun k hk => ?_, fun y hy => ?_⟩
    · obtain ⟨α, hα, he⟩ := h.coeff k hk
      rw [aget_shiftArr a M hk]
      match k with
      | 0 => exact ⟨α, by simpa using hα, by simpa [hG, sqJet] using he⟩
      | 1 => exact ⟨α, by simpa using hα, by simpa [hG, sqJet] using he⟩
      | 2 =>
        refine ⟨α - M / 2 ^ 80, by simpa using mem_shift M hα, ?_⟩
        have e : G 2 c * ρ ^ 2 - (α - M / 2 ^ 80) = F 2 c * ρ ^ 2 - α := by
          rw [← hμρ]; simp only [hG, sqJet]; ring
        rw [e]; exact he
      | k + 3 =>
        refine ⟨α, by simpa using hα, ?_⟩
        simpa [hG, sqJet] using he
    · obtain ⟨n, rfl⟩ : ∃ n, K = n + 3 := ⟨K - 3, by omega⟩
      simpa [hG, sqJet] using h.rem y hy
  have hpos : 0 < lbSecond (shiftArr a K 2 M) err B K := by
    have e : lbSecond (shiftArr a K 2 M) err B K = lbSecond a err B K - 2 * M := by
      unfold lbSecond
      have h1 : sumInt (fun i => (((i + 3) * (i + 2) : ℕ) : ℤ) *
            ((aget (shiftArr a K 2 M) (i + 3)).absHi + aget err (i + 3))) (K - 3) =
          sumInt (fun i => (((i + 3) * (i + 2) : ℕ) : ℤ) *
            ((aget a (i + 3)).absHi + aget err (i + 3))) (K - 3) := by
        rw [sumInt_eq, sumInt_eq]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [aget_shiftArr a M (by have := Finset.mem_range.mp hk; omega), if_neg (by omega)]
      rw [h1, aget_shiftArr a M (by omega : 2 < K), if_pos rfl]
      unfold RB.lo
      ring
    rw [e]; omega
  have g0 : G 0 c = 0 := by simp [hG, sqJet, h0]
  have g1 : G 1 c = 0 := by simp [hG, sqJet, h1]
  rcases eq_or_ne x c with rfl | hne
  · rw [h0]; simp
  · have := pos_of_lbSecond hGj hρ hc hK hcell hpos g0 g1 hx hne
    simp only [hG, sqJet] at this
    linarith

/-! ### The cells of `F₁` -/

attribute [local irreducible] mkA6 kappaR zetaR memo mkCtx mkEnv

lemma growth_bound {c : RB} {γ : ℝ} (hc : c.Mem γ) (hγ : 0 ≤ γ) {hi : ℕ} {s : ℝ}
    (hs : s ≤ (hi : ℝ) / 8192) :
    γ * Real.exp (π * h * s) * 2 ^ 80 ≤ ((growth c hi : ℤ) : ℝ) := by
  have h1 : (RB.ofFrac (hi : ℤ) 8192).Mem ((hi : ℝ) / 8192) := by
    simpa using RB.mem_ofFrac (hi : ℤ) (q := 8192) (by norm_num)
  have h2 := RB.le_hi (RB.mem_mul hc (mem_rbexp (RB.mem_mul mem_pthR h1)))
  refine le_trans ?_ h2
  have hp : 0 ≤ pth := mul_nonneg Real.pi_pos.le OAI.SharpPlanar.h_pos.le
  have h3 : Real.exp (π * h * s) ≤ Real.exp (pth * ((hi : ℝ) / 8192)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hp)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hγ) (by positivity)

noncomputable def etaV : ℝ := 3497 / 1000000000
noncomputable def kap1V : ℝ := 47 / 10

lemma mem_etaR : etaR.Mem etaV := by
  unfold etaR etaV
  simpa using RB.mem_ofFrac 3497 (q := 1000000000) (by norm_num)

lemma mem_kap1R : kap1R.Mem kap1V := by
  unfold kap1R kap1V
  simpa using RB.mem_ofFrac 47 (q := 10) (by norm_num)

section env

variable {q : Quad} {r : Coef × Coef} (ok : EnvOk q r)

include ok in
lemma valCheckQ_sound {cn rn : ℕ} (hv : valCheckQ (mkEnv q r) cn rn = true)
    {x1 x2 : X} (hx : Close r x1 x2) {s : ℝ}
    (hs : s ∈ Icc ((cn : ℝ) / 8192 - (rn : ℝ) / 8192) ((cn : ℝ) / 8192 + (rn : ℝ) / 8192)) :
    etaV * Real.exp (π * h * s) ≤ Fs 0 x1 x2 0 s := by
  unfold valCheckQ at hv
  rw [Bool.and_eq_true] at hv
  obtain ⟨hc, hv⟩ := hv
  split at hv
  · rename_i a B ha hB
    rw [decide_eq_true_iff] at hv
    obtain ⟨h0, h1, _, _⟩ := cellOk_spec hc
    obtain ⟨p1, p2⟩ := cell_pos_radius h0 h1
    have h3 := le_of_lbVal (isJet_Fs 0 x1 x2) p1 p2 (by decide) (cellData ok hc ha hB hx) hv hs
    have h4 := growth_bound mem_etaR (by unfold etaV; norm_num) (hi := cn + rn) (s := s)
      (by push_cast; rw [add_div]; exact hs.2)
    rw [← le_div_iff₀ (by positivity)] at h4
    exact h4.trans h3.le
  · exact absurd hv (by simp)

include ok in
lemma checkRegQ_sound {x1 x2 : X} (hx : Close r x1 x2) :
    ∀ (f lo hi : ℕ), checkRegQ (mkEnv q r) f lo hi = true →
      ∀ s ∈ Icc ((lo : ℝ) / 4096) ((hi : ℝ) / 4096),
        etaV * Real.exp (π * h * s) ≤ Fs 0 x1 x2 0 s := by
  intro f
  induction f with
  | zero => intro lo hi hv; simp [checkRegQ] at hv
  | succ f ih =>
    intro lo hi hv s hs
    rw [checkRegQ, Bool.or_eq_true] at hv
    simp only [Bool.and_eq_true, decide_eq_true_iff] at hv
    rcases hv with ⟨⟨hlh, _⟩, hv⟩ | ⟨⟨_, h1⟩, h2⟩
    · refine valCheckQ_sound ok hv hx ?_
      have e1 : ((lo + hi : ℕ) : ℝ) / 8192 - ((hi - lo : ℕ) : ℝ) / 8192 = (lo : ℝ) / 4096 := by
        rw [Nat.cast_add, Nat.cast_sub hlh]; ring
      have e2 : ((lo + hi : ℕ) : ℝ) / 8192 + ((hi - lo : ℕ) : ℝ) / 8192 = (hi : ℝ) / 4096 := by
        rw [Nat.cast_add, Nat.cast_sub hlh]; ring
      rw [e1, e2]; exact hs
    · rcases le_total s ((((lo + hi) / 2 : ℕ) : ℝ) / 4096) with hm | hm
      · exact ih _ _ h1 s ⟨hs.1, hm⟩
      · exact ih _ _ h2 s ⟨hm, hs.2⟩

include ok in
lemma quadCheck_sound {m rn : ℕ} {M : ℤ} (hm : 0 < m ∧ m % 12 ∈ residues)
    (hv : quadCheck (mkEnv q r) m rn M = true) {x1 x2 : X} (hx : Close r x1 x2)
    (hsys : sys (x1, x2) = rhs) {s : ℝ} (hs : |s - m| ≤ (rn : ℝ) / 8192) :
    (M : ℝ) / 2 ^ 80 / ((rn : ℝ) / 8192) ^ 2 * (s - m) ^ 2 ≤ Fs 0 x1 x2 0 s := by
  unfold quadCheck at hv
  rw [Bool.and_eq_true] at hv
  obtain ⟨hc, hv⟩ := hv
  split at hv
  · rename_i a B ha hB
    rw [decide_eq_true_iff] at hv
    obtain ⟨h0, h1, _, _⟩ := cellOk_spec hc
    obtain ⟨p1, p2⟩ := cell_pos_radius h0 h1
    have ec : ((8192 * m : ℕ) : ℝ) / 8192 = (m : ℝ) := by
      rw [Nat.cast_mul]; push_cast; ring
    have hD := cellData ok hc ha hB hx
    rw [ec] at p2 hD
    have hnode := Fs_node hsys 0 ⟨m, hm⟩
    have hs' := abs_le.mp hs
    exact le_of_lbSecond (isJet_Fs 0 x1 x2) p1 p2 (by decide) hD hv hnode.1 hnode.2
      ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  · exact absurd hv (by simp)

include ok in
lemma ringCheck_sound {m r0 r1 : ℕ} (hm : 0 < m ∧ m % 12 ∈ residues)
    (hv : ringCheck (mkEnv q r) m r0 r1 = true) {x1 x2 : X} (hx : Close r x1 x2)
    (hsys : sys (x1, x2) = rhs) {s : ℝ} (h0 : (r0 : ℝ) / 8192 ≤ |s - m|)
    (h1 : |s - m| ≤ (r1 : ℝ) / 8192) : etaV * Real.exp (π * h * s) ≤ Fs 0 x1 x2 0 s := by
  unfold ringCheck at hv
  rw [Bool.and_eq_true, decide_eq_true_iff] at hv
  obtain ⟨hr0, hv⟩ := hv
  have hr1 : 0 < r1 := by
    unfold quadCheck at hv
    rw [Bool.and_eq_true] at hv
    exact (cellOk_spec hv.1).1
  have hq := quadCheck_sound ok hm hv hx hsys h1
  set g : ℤ := growth etaR (8192 * m + r1) with hg
  have h4 := growth_bound mem_etaR (by unfold etaV; norm_num) (hi := 8192 * m + r1) (s := s) (by
    have := (abs_le.mp h1).2
    push_cast; linarith)
  rw [← hg] at h4
  have hr0' : (0 : ℝ) < r0 := by exact_mod_cast hr0
  have hr1' : (0 : ℝ) < r1 := by exact_mod_cast hr1
  set M : ℤ := g * (r1 * r1 : ℕ) / ((r0 * r0 : ℕ) : ℤ) + 1 with hM
  have hpos : (0 : ℤ) < ((r0 * r0 : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hr0 hr0
  have hMg : (g : ℝ) * (r1 : ℝ) ^ 2 ≤ (M : ℝ) * (r0 : ℝ) ^ 2 := by
    have := (Int.lt_ediv_add_one_mul_self (g * (r1 * r1 : ℕ)) hpos).le
    rw [← hM] at this
    have h5 : ((g * (r1 * r1 : ℕ) : ℤ) : ℝ) ≤ ((M * ((r0 * r0 : ℕ) : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast this
    push_cast at h5
    nlinarith [h5]
  have hg0 : (0 : ℝ) ≤ g := le_trans (by unfold etaV; positivity) h4
  have hM0 : (0 : ℝ) ≤ M := by
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.mp hneg) (pow_pos hr0' 2)
    have h6 : 0 ≤ (g : ℝ) * (r1 : ℝ) ^ 2 := by positivity
    linarith
  have hsq : ((r0 : ℝ) / 8192) ^ 2 ≤ (s - m) ^ 2 := by
    rw [← sq_abs (s - m)]
    exact pow_le_pow_left₀ (by positivity) h0 2
  refine le_trans ?_ hq
  have h5 : (M : ℝ) / 2 ^ 80 / ((r1 : ℝ) / 8192) ^ 2 * ((r0 : ℝ) / 8192) ^ 2 ≤
      (M : ℝ) / 2 ^ 80 / ((r1 : ℝ) / 8192) ^ 2 * (s - m) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  refine le_trans ?_ h5
  have e : (M : ℝ) / 2 ^ 80 / ((r1 : ℝ) / 8192) ^ 2 * ((r0 : ℝ) / 8192) ^ 2 =
      (M : ℝ) * (r0 : ℝ) ^ 2 / (r1 : ℝ) ^ 2 / 2 ^ 80 := by
    field_simp
  rw [e, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right h4 (by positivity)).trans hMg

include ok in
lemma ringsCheck_sound {m : ℕ} (hm : 0 < m ∧ m % 12 ∈ residues)
    (hv : ringsCheck (mkEnv q r) m = true) {x1 x2 : X} (hx : Close r x1 x2)
    (hsys : sys (x1, x2) = rhs) {s : ℝ} (h0 : 1 / 50 ≤ |s - m|) (h1 : |s - m| ≤ 1 / 32) :
    etaV * Real.exp (π * h * s) ≤ Fs 0 x1 x2 0 s := by
  unfold ringsCheck at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := hv
  rcases le_total |s - m| ((172 : ℕ) / 8192 : ℝ) with c | c
  · exact ringCheck_sound ok hm a1 hx hsys (le_trans (by norm_num) h0) c
  rcases le_total |s - m| ((184 : ℕ) / 8192 : ℝ) with c' | c'
  · exact ringCheck_sound ok hm a2 hx hsys c c'
  rcases le_total |s - m| ((200 : ℕ) / 8192 : ℝ) with d | d
  · exact ringCheck_sound ok hm a3 hx hsys c' d
  rcases le_total |s - m| ((224 : ℕ) / 8192 : ℝ) with d' | d'
  · exact ringCheck_sound ok hm a4 hx hsys d d'
  · exact ringCheck_sound ok hm a5 hx hsys d' (h1.trans (by norm_num))

include ok in
lemma kap1Check_sound (hv : kap1Check (mkEnv q r) = true) {x1 x2 : X} (hx : Close r x1 x2)
    (hsys : sys (x1, x2) = rhs) {s : ℝ} (hs : |s - 1| ≤ 1 / 50) :
    kap1V * (s - 1) ^ 2 * Real.exp (π * h * s) ≤ Fs 0 x1 x2 0 s := by
  have h1 : |s - ((1 : ℕ) : ℝ)| ≤ ((164 : ℕ) : ℝ) / 8192 := by
    rw [Nat.cast_one]; exact hs.trans (by norm_num)
  have hq := quadCheck_sound ok (m := 1) (by decide) hv hx hsys h1
  set g : ℤ := growth kap1R (8192 + 164) with hg
  have h4 := growth_bound mem_kap1R (by unfold kap1V; norm_num) (hi := 8192 + 164) (s := s) (by
    have := (abs_le.mp hs).2
    push_cast; linarith)
  rw [← hg] at h4
  set M : ℤ := g * (164 * 164 : ℕ) / ((8192 * 8192 : ℕ) : ℤ) + 1 with hM
  have hMg : (g : ℝ) * 164 ^ 2 ≤ (M : ℝ) * 8192 ^ 2 := by
    have := (Int.lt_ediv_add_one_mul_self (g * (164 * 164 : ℕ))
      (by norm_num : (0 : ℤ) < ((8192 * 8192 : ℕ) : ℤ))).le
    rw [← hM] at this
    have h5 : ((g * (164 * 164 : ℕ) : ℤ) : ℝ) ≤ ((M * ((8192 * 8192 : ℕ) : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast this
    push_cast at h5
    linarith
  rw [Nat.cast_one] at hq
  refine le_trans ?_ hq
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have e : (M : ℝ) / 2 ^ 80 / (((164 : ℕ) : ℝ) / 8192) ^ 2 = (M : ℝ) * 8192 ^ 2 / 164 ^ 2 / 2 ^ 80 := by
    push_cast; field_simp
  rw [e, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right h4 (by positivity)).trans hMg

include ok in
/-- Near the origin `F₁` is huge. -/
lemma direct_origin_quant {x1 x2 : X} (hx : Close r x1 x2) {s : ℝ} (hs : 0 < s)
    (hs8 : s ≤ 1 / 8) : etaV * Real.exp (π * h * s) ≤ Fs 0 x1 x2 0 s := by
  rw [Fs_zero_direct x1 x2 hs]
  have hV := VS_lower hs hs8
  have hT : VS s ≤ T1 s := by
    unfold LJ.T1
    exact le_mul_of_one_le_left (by linarith)
      (Real.one_le_exp (mul_nonneg (mul_nonneg Real.pi_pos.le OAI.SharpPlanar.h_pos.le) hs.le))
  have hH := (le_abs_self _).trans (abs_Hf_le (p := data1 x1) (p' := data2 x2) hs.le)
  have n1 := (normOk1 ok).2
  have n2 := (normOk2 ok).2
  have v1 := Vbound (p := data1 x1) (co := r.1) hx.1
  have v2 := Vbound (p := data2 x2) (co := r.2) hx.2
  have b1 : Vval (data1 x1) r.1 ≤ 6000 := by
    unfold Vval
    have e1 : |(data1 x1).C| = 1 / 2 := by
      have : (data1 x1).C = -1 / 2 := rfl
      rw [this, abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)]; norm_num
    have e2 : |(data1 x1).c₀| + |(data1 x1).d₀| ≤ 10 := extras1 x1
    rw [e1]; linarith
  have b2 : Vval (data2 x2) r.2 ≤ 6000 := by
    unfold Vval
    have e1 : |(data2 x2).C| = 1 / 2 := by
      have : (data2 x2).C = 1 / 2 := rfl
      rw [this, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have e2 : |(data2 x2).c₀| + |(data2 x2).d₀| ≤ 10 := extras2 x2
    rw [e1]; linarith
  have h2 := mul_le_mul_of_nonneg_right (v2.trans b2) (by norm_num : (0 : ℝ) ≤ 29 / 10)
  have h1 := v1.trans b1
  have hexp : Real.exp (π * h * s) ≤ 3 := by
    have hh : h = 2 / 5 := rfl
    have hp := Real.pi_lt_four
    have : π * h * s ≤ 1 := by
      rw [hh]
      have := mul_le_mul hp.le hs8 hs.le (by norm_num)
      linarith
    exact (Real.exp_le_exp.mpr this).trans (by linarith [Real.exp_one_lt_d9])
  have hη : etaV * Real.exp (π * h * s) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hexp (show 0 ≤ etaV by unfold etaV; norm_num)
    refine this.trans ?_
    unfold etaV; norm_num
  linarith

include ok in
/-- (N1) and (N2) for `F₁`. -/
theorem localCore_sound (hv : localCore (mkEnv q r) = true) {x1 x2 : X} (hx : Close r x1 x2)
    (hsys : sys (x1, x2) = rhs) :
    (∀ s : ℝ, 0 < s → s ≤ 4 - 1 / 16 → 1 / 50 ≤ |s - 1| → 1 / 50 ≤ |s - 3| →
      etaV * Real.exp (π * h * s) ≤ Fs 0 x1 x2 0 s) ∧
    (∀ s : ℝ, |s - 1| ≤ 1 / 50 →
      kap1V * (s - 1) ^ 2 * Real.exp (π * h * s) ≤ Fs 0 x1 x2 0 s) := by
  unfold localCore at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨r1, n1⟩, r2⟩, n3⟩, r3⟩, k1⟩ := hv
  refine ⟨fun s hs hs4 h1 h3 => ?_, fun s hs => kap1Check_sound ok k1 hx hsys hs⟩
  rcases le_or_gt s (1 / 8) with c0 | c0
  · exact direct_origin_quant ok hx hs c0
  rcases le_or_gt s (1 - 1 / 32) with c1 | c1
  · exact checkRegQ_sound ok hx _ _ _ r1 s ⟨by push_cast; linarith, by push_cast; linarith⟩
  rcases le_or_gt s (1 + 1 / 32) with c2 | c2
  · exact ringsCheck_sound ok (m := 1) (by decide) n1 hx hsys (by simpa using h1)
      (by rw [Nat.cast_one, abs_le]; constructor <;> linarith)
  rcases le_or_gt s (3 - 1 / 32) with c3 | c3
  · exact checkRegQ_sound ok hx _ _ _ r2 s ⟨by push_cast; linarith, by push_cast; linarith⟩
  rcases le_or_gt s (3 + 1 / 32) with c4 | c4
  · exact ringsCheck_sound ok (m := 3) (by decide) n3 hx hsys (by simpa using h3)
      (by push_cast; rw [abs_le]; constructor <;> linarith)
  · exact checkRegQ_sound ok hx _ _ _ r3 s ⟨by push_cast; linarith, by push_cast; linarith⟩

end env

end LJCheck
