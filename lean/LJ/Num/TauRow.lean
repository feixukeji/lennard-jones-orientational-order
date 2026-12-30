import LJ.Num.TauJet
import LJ.Num.TauTgt

/-! Soundness of the row, cell and cover checks (one-parameter family of profiles). -/

open Set
open scoped Real

namespace LJCheck

open OAI.SharpPlanar (Node X CardinalData positiveData)

attribute [local irreducible] mkA6 kappaR zetaR memo mkCtx mkTEnv

/-! ### Jets on the whole line -/

namespace IsJetA

variable {F G : ℕ → ℝ → ℝ}

lemma add (hF : IsJetA F) (hG : IsJetA G) : IsJetA (fun k x => F k x + G k x) := by
  intro k x
  exact ((hF k x).add (hG k x)).congr_deriv (by ring)

lemma const_mul (a : ℝ) (hF : IsJetA F) : IsJetA (fun k x => a * F k x) := by
  intro k x
  exact ((hF k x).const_mul a).congr_deriv (by ring)

lemma zero : IsJetA (fun _ _ => 0) := by
  intro k x
  simpa using hasDerivAt_const x (0 : ℝ)

lemma shift (hF : IsJetA F) : IsJetA (fun k x => (k + 1) * F (k + 1) x) := by
  intro k x
  refine ((hF (k + 1) x).const_mul ((k : ℝ) + 1)).congr_deriv ?_
  push_cast; ring

end IsJetA

lemma isJetA_HJ (p q : CardinalData) : IsJetA (HJ p q) := by
  intro k s
  have h := ((OAI.SharpPlanar.cardinalSeries_hasDerivAt p k s).add
    (OAI.SharpPlanar.K_hasDerivAt q k s)).div_const (k.factorial : ℝ)
  have e : (fun s => HJ p q k s) =
      fun s => (OAI.SharpPlanar.cardinalSeries p k s + OAI.SharpPlanar.K q k s) /
        (k.factorial : ℝ) := by
    funext x; unfold HJ Hex; rw [one_pow, mul_one]
  change HasDerivAt (fun s => HJ p q k s) _ s
  rw [e]
  refine h.congr_deriv ?_
  unfold HJ Hex
  rw [one_pow, mul_one, Nat.factorial_succ]
  have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have h2 : ((k : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

/-- Lower bound for the zeroth term of a jet on an interval. -/
lemma jet_lower {F : ℕ → ℝ → ℝ} (hF : IsJetA F) {c ρ b : ℝ} (hρ : 0 < ρ) (n : ℕ) (u : ℕ → ℝ)
    (hu : ∀ k < n, |F (k + 1) c * ρ ^ (k + 1)| ≤ u k)
    (hb : ∀ x ∈ Icc (c - ρ) (c + ρ), |F (n + 1) x| * ρ ^ (n + 1) ≤ b) {x : ℝ}
    (hx : x ∈ Icc (c - ρ) (c + ρ)) :
    F 0 c - ∑ k ∈ Finset.range n, u k - b ≤ F 0 x := by
  -- translate to the half line
  set a : ℝ := c - ρ - 1 with ha
  set G : ℕ → ℝ → ℝ := fun k y => F k (y + a) with hG
  have hGj : IsJet G := by
    intro k y _
    have h := (hF k (y + a)).comp y ((hasDerivAt_id' y).add_const a)
    rw [mul_one] at h
    exact h
  have hB : ∀ y ∈ Icc (ρ + 1 - ρ) (ρ + 1 + ρ), |G (n + 1) y| * ρ ^ (n + 1) ≤ b := by
    intro y hy
    refine hb _ ⟨?_, ?_⟩
    · rw [ha]; linarith [hy.1]
    · rw [ha]; linarith [hy.2]
  set σ := (x - c) / ρ with hσd
  have hxσ : ρ + 1 + ρ * σ + a = x := by
    rw [hσd, mul_div_cancel₀ _ hρ.ne', ha]; ring
  have hσ : |σ| ≤ 1 := by
    rw [hσd, abs_div, abs_of_pos hρ, div_le_one hρ, abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hT := taylor_bound hGj hρ (by linarith : ρ < ρ + 1) (n + 1) hB hσ
  have hb0 : 0 ≤ b := (mul_nonneg (abs_nonneg _) (pow_nonneg hρ.le _)).trans
    (hb c ⟨by linarith, by linarith⟩)
  have hT' := (abs_le.mp (hT.trans (mul_le_of_le_one_right hb0
    (pow_le_one₀ (abs_nonneg _) hσ)))).1
  have hca : ρ + 1 + a = c := by rw [ha]; ring
  rw [Finset.sum_range_succ'] at hT'
  simp only [hG, hxσ, hca, pow_zero, mul_one] at hT'
  have htail : -(∑ k ∈ Finset.range n, u k) ≤
      ∑ k ∈ Finset.range n, F (k + 1) c * ρ ^ (k + 1) * σ ^ (k + 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    refine neg_le_of_abs_le ?_
    rw [abs_mul (F (k + 1) c * ρ ^ (k + 1)), abs_pow σ]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hσ)).trans
      (hu k (Finset.mem_range.mp hk))
  linarith

/-- The three lower bounds of the checker. -/
lemma lbVal_le {F : ℕ → ℝ → ℝ} (hF : IsJetA F) {c ρ : ℝ} (hρ : 0 < ρ) {a err B K} (hK : 1 ≤ K)
    (h : CellData F c ρ a err B K) {x : ℝ} (hx : x ∈ Icc (c - ρ) (c + ρ)) :
    (lbVal a err B K : ℝ) ≤ F 0 x * 2 ^ 80 := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  have p : (0 : ℝ) < 2 ^ 80 := by positivity
  have key := jet_lower hF hρ n
    (fun k => (((aget a (k + 1)).absHi + aget err (k + 1) : ℤ) : ℝ) / 2 ^ 80)
    (b := (B : ℝ) / 2 ^ 80)
    (fun k hk => by
      rw [le_div_iff₀ p]; exact h.abs_coeff_le (by omega))
    (fun y hy => by rw [le_div_iff₀ p]; exact h.rem y hy) hx
  have h0 := h.lo_coeff (k := 0) (by omega)
  simp only [pow_zero, mul_one] at h0
  have h2 := mul_le_mul_of_nonneg_right key p.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ p.ne', Finset.sum_mul,
    Finset.sum_congr rfl fun k _ => div_mul_cancel₀ _ p.ne'] at h2
  unfold lbVal
  rw [Nat.add_sub_cancel, sumInt_eq]
  push_cast at h0 h2 ⊢
  linarith

lemma lbDeriv_le {F : ℕ → ℝ → ℝ} (hF : IsJetA F) {c ρ : ℝ} (hρ : 0 < ρ) {a err B K} (hK : 2 ≤ K)
    (h : CellData F c ρ a err B K) {x : ℝ} (hx : x ∈ Icc (c - ρ) (c + ρ)) :
    (lbDeriv a err B K : ℝ) ≤ F 1 x * ρ * 2 ^ 80 := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 2 := ⟨K - 2, by omega⟩
  have p : (0 : ℝ) < 2 ^ 80 := by positivity
  have hG := hF.shift.const_mul ρ
  have key := jet_lower hG hρ n
    (fun k => ((k : ℝ) + 2) * ((((aget a (k + 2)).absHi + aget err (k + 2) : ℤ) : ℝ) / 2 ^ 80))
    (b := ((n : ℝ) + 2) * ((B : ℝ) / 2 ^ 80))
    (fun k hk => by
      have h1 := h.abs_coeff_le (k := k + 2) (by omega)
      rw [← le_div_iff₀ p] at h1
      have e : ρ * ((((k + 1 : ℕ) : ℝ) + 1) * F (k + 1 + 1) c) * ρ ^ (k + 1) =
          ((k : ℝ) + 2) * (F (k + 2) c * ρ ^ (k + 2)) := by push_cast; ring
      rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity))
    (fun y hy => by
      have h1 := h.rem y hy
      rw [← le_div_iff₀ p] at h1
      have e : |ρ * ((((n + 1 : ℕ) : ℝ) + 1) * F (n + 1 + 1) y)| * ρ ^ (n + 1) =
          ((n : ℝ) + 2) * (|F (n + 2) y| * ρ ^ (n + 2)) := by
        rw [abs_mul, abs_mul, abs_of_pos hρ,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1)]
        push_cast; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)) hx
  have h0 := h.lo_coeff (k := 1) (by omega)
  simp only [pow_one] at h0
  have h2 := mul_le_mul_of_nonneg_right key p.le
  have hsum : (∑ k ∈ Finset.range n, ((k : ℝ) + 2) *
      ((((aget a (k + 2)).absHi + aget err (k + 2) : ℤ) : ℝ) / 2 ^ 80)) * 2 ^ 80 =
      ∑ k ∈ Finset.range n, ((k : ℝ) + 2) *
        (((aget a (k + 2)).absHi + aget err (k + 2) : ℤ) : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, div_mul_cancel₀ _ p.ne']
  have hBe : ((n : ℝ) + 2) * ((B : ℝ) / 2 ^ 80) * 2 ^ 80 = ((n : ℝ) + 2) * B := by
    rw [mul_assoc, div_mul_cancel₀ _ p.ne']
  rw [sub_mul, sub_mul, hsum, hBe] at h2
  unfold lbDeriv
  rw [Nat.add_sub_cancel, sumInt_eq]
  push_cast at h0 h2 ⊢
  simp only [zero_add, one_mul] at h2
  have e1 : ρ * F 1 c * 2 ^ 80 = F 1 c * ρ * 2 ^ 80 := by ring
  have e2 : ρ * F 1 x * 2 ^ 80 = F 1 x * ρ * 2 ^ 80 := by ring
  rw [e1, e2] at h2
  linarith

lemma lbSecond_le {F : ℕ → ℝ → ℝ} (hF : IsJetA F) {c ρ : ℝ} (hρ : 0 < ρ) {a err B K} (hK : 3 ≤ K)
    (h : CellData F c ρ a err B K) {x : ℝ} (hx : x ∈ Icc (c - ρ) (c + ρ)) :
    (lbSecond a err B K : ℝ) ≤ 2 * F 2 x * (ρ * ρ) * 2 ^ 80 := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 3 := ⟨K - 3, by omega⟩
  have p : (0 : ℝ) < 2 ^ 80 := by positivity
  have hG := (hF.shift.shift).const_mul (ρ * ρ)
  have key := jet_lower hG hρ n
    (fun k => ((k : ℝ) + 3) * ((k : ℝ) + 2) *
      ((((aget a (k + 3)).absHi + aget err (k + 3) : ℤ) : ℝ) / 2 ^ 80))
    (b := ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((B : ℝ) / 2 ^ 80))
    (fun k hk => by
      have h1 := h.abs_coeff_le (k := k + 3) (by omega)
      rw [← le_div_iff₀ p] at h1
      have e : ρ * ρ * ((((k + 1 : ℕ) : ℝ) + 1) * ((((k + 1 + 1 : ℕ) : ℝ) + 1) *
          F (k + 1 + 1 + 1) c)) * ρ ^ (k + 1) =
          ((k : ℝ) + 3) * ((k : ℝ) + 2) * (F (k + 3) c * ρ ^ (k + 3)) := by push_cast; ring
      rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 3) * ((k : ℝ) + 2))]
      exact mul_le_mul_of_nonneg_left h1 (by positivity))
    (fun y hy => by
      have h1 := h.rem y hy
      rw [← le_div_iff₀ p] at h1
      have e : |ρ * ρ * ((((n + 1 : ℕ) : ℝ) + 1) * ((((n + 1 + 1 : ℕ) : ℝ) + 1) *
          F (n + 1 + 1 + 1) y))| * ρ ^ (n + 1) =
          ((n : ℝ) + 3) * ((n : ℝ) + 2) * (|F (n + 3) y| * ρ ^ (n + 3)) := by
        rw [abs_mul (ρ * ρ), abs_mul (((n + 1 : ℕ) : ℝ) + 1), abs_mul (((n + 1 + 1 : ℕ) : ℝ) + 1),
          abs_of_pos (mul_pos hρ hρ),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 + 1 : ℕ) : ℝ) + 1)]
        push_cast; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)) hx
  have h0 := h.lo_coeff (k := 2) (by omega)
  have h2 := mul_le_mul_of_nonneg_right key p.le
  have hsum : (∑ k ∈ Finset.range n, ((k : ℝ) + 3) * ((k : ℝ) + 2) *
      ((((aget a (k + 3)).absHi + aget err (k + 3) : ℤ) : ℝ) / 2 ^ 80)) * 2 ^ 80 =
      ∑ k ∈ Finset.range n, ((k : ℝ) + 3) * ((k : ℝ) + 2) *
        (((aget a (k + 3)).absHi + aget err (k + 3) : ℤ) : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, div_mul_cancel₀ _ p.ne']
  have hBe : ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((B : ℝ) / 2 ^ 80) * 2 ^ 80 =
      ((n : ℝ) + 3) * ((n : ℝ) + 2) * B := by
    rw [mul_assoc, div_mul_cancel₀ _ p.ne']
  rw [sub_mul, sub_mul, hsum, hBe] at h2
  unfold lbSecond
  have hn1 : n + 3 - 1 = n + 2 := by omega
  rw [Nat.add_sub_cancel, sumInt_eq, hn1]
  push_cast at h0 h2 ⊢
  norm_num at h2
  have e1 : ρ * ρ * (2 * F 2 c) * 2 ^ 80 = 2 * (F 2 c * ρ ^ 2 * 2 ^ 80) := by ring
  have e2 : ρ * ρ * (2 * F 2 x) * 2 ^ 80 = 2 * F 2 x * (ρ * ρ) * 2 ^ 80 := by ring
  norm_num at e1 e2 h0 ⊢
  rw [e1, e2] at h2
  linarith

/-! ### The functions of a row -/

/-- The combination of the fundamental solutions with coefficients `co`. -/
noncomputable def combJ (x : ℕ → X × X) (co : List (ℕ × ℝ)) (k : ℕ) (s : ℝ) : ℝ :=
  (co.map fun p => p.2 * HJ (fundP x p.1) (fundQ x p.1) k s).sum

lemma isJetA_combJ (x : ℕ → X × X) (co : List (ℕ × ℝ)) : IsJetA (combJ x co) := by
  induction co with
  | nil => exact IsJetA.zero
  | cons p co ih =>
    have h := ((isJetA_HJ (fundP x p.1) (fundQ x p.1)).const_mul p.2).add ih
    have e : combJ x (p :: co) = fun k s => p.2 * HJ (fundP x p.1) (fundQ x p.1) k s +
        combJ x co k s := by
      funext k s; simp [combJ]
    rw [e]; exact h

/-- The function of a row: target, combination, contribution of the far nodes. -/
noncomputable def rowF (u : Bool) (t A B C : ℝ) (x : ℕ → X × X) (co : List (ℕ × ℝ)) (y1 y2 : X)
    (k : ℕ) (s : ℝ) : ℝ :=
  (if u then tgJ t A B C k s else 0) + combJ x co k s +
    HJ (positiveData y1) (positiveData y2) k s

lemma isJetA_rowF (u : Bool) (t A B C : ℝ) (x : ℕ → X × X) (co : List (ℕ × ℝ)) (y1 y2 : X) :
    IsJetA (rowF u t A B C x co y1 y2) := by
  have h1 : IsJetA (fun k s => if u then tgJ t A B C k s else 0) := by
    cases u
    · simpa using IsJetA.zero
    · simpa using isJet_tgJ t A B C
  exact (h1.add (isJetA_combJ x co)).add (isJetA_HJ _ _)

/-- The coefficients of a row at the parameter `z`. -/
def CoAt (R : Row) (z : ℝ) (co : List (ℕ × ℝ)) : Prop :=
  List.Forall₂ (fun p v => p.1 = v.1 ∧ v.1 < 30 ∧ p.2.Mem z v.2) R.co co

/-- `∑ |a_f| w_f`. -/
noncomputable def absComb (co : List (ℕ × ℝ)) (w : ℕ → ℝ) : ℝ := (co.map fun p => |p.2| * w p.1).sum

section sound

variable {q : Quad} {r : Array (Coef × Coef)} (ok : TEnvOk q r) {z : ℝ} (hz : |z| ≤ 1)

lemma foldl_TM {lc : List (ℕ × TM)} {co : List (ℕ × ℝ)}
    (h : List.Forall₂ (fun p v => p.1 = v.1 ∧ v.1 < 30 ∧ p.2.Mem z v.2) lc co)
    (J : ℕ → RB) (w : ℕ → ℝ) (hJ : ∀ f < 30, (J f).Mem (w f)) :
    ∀ (acc : TM) (v0 : ℝ), acc.Mem z v0 →
      (lc.foldl (fun v p => v + TM.smul (J p.1) p.2) acc).Mem z
        (v0 + (co.map fun p => p.2 * w p.1).sum) := by
  induction h with
  | nil => intro acc v0 h0; simpa using h0
  | cons hp _ ih =>
    rename_i a b l1 l2 _
    intro acc v0 h0
    obtain ⟨h1, h2, h3⟩ := hp
    have h4 := TM.mem_add h0 (TM.mem_smul (h1 ▸ hJ b.1 h2 : (J a.1).Mem (w b.1)) h3)
    have h5 := ih _ _ h4
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    convert h5 using 1
    ring

include hz in
lemma foldl_abs {lc : List (ℕ × TM)} {co : List (ℕ × ℝ)}
    (h : List.Forall₂ (fun p v => p.1 = v.1 ∧ v.1 < 30 ∧ p.2.Mem z v.2) lc co)
    (B : ℕ → RB) (w : ℕ → ℝ) (hB : ∀ f < 30, (B f).Mem (w f)) :
    ∀ (acc : RB) (v0 : ℝ), acc.Mem v0 →
      (lc.foldl (fun v p => v + absB p.2.coll * B p.1) acc).Mem (v0 + absComb co w) := by
  unfold absComb
  induction h with
  | nil => intro acc v0 h0; simpa using h0
  | cons hp _ ih =>
    rename_i a b l1 l2 _
    intro acc v0 h0
    obtain ⟨h1, h2, h3⟩ := hp
    have h4 := RB.mem_add h0 (RB.mem_mul (mem_absB (TM.mem_coll hz h3))
      (h1 ▸ hB b.1 h2 : (B a.1).Mem (w b.1)))
    have h5 := ih _ _ h4
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    convert h5 using 1
    ring

lemma coAt_lt {R : Row} {co : List (ℕ × ℝ)} (h : CoAt R z co) : ∀ p ∈ co, p.1 < 30 := by
  unfold CoAt at h
  intro p hp
  generalize R.co = l at h
  induction h with
  | nil => simp at hp
  | cons h1 _ ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h1.2.1
    · exact ih hp

lemma abs_comb_le (x : ℕ → X × X) {co : List (ℕ × ℝ)} (hco : ∀ p ∈ co, p.1 < 30) (k : ℕ)
    (s e : ℝ) (w : ℕ → ℝ)
    (hw : ∀ f < 30, |HJ (fundP x f) (fundQ x f) k s| * e ≤ w f) :
    |combJ x co k s| * e ≤ absComb co w ∨ e < 0 := by
  rcases lt_or_ge e 0 with he | he
  · exact Or.inr he
  refine Or.inl ?_
  unfold combJ absComb
  induction co with
  | nil => simp
  | cons p co ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    have h1 := ih fun p' hp' => hco p' (List.mem_cons_of_mem _ hp')
    have h2 := mul_le_mul_of_nonneg_left (hw p.1 (hco p List.mem_cons_self)) (abs_nonneg p.2)
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) he).trans ?_
    rw [add_mul]
    refine add_le_add ?_ h1
    rw [abs_mul, mul_assoc]; exact h2

lemma mem_tauY : tauY.Mem (4 / 10 ^ 8) := by
  have h := RB.mem_ofFrac 4 (q := 100000000) (by norm_num)
  unfold tauY
  convert h using 1
  norm_num

include ok hz in
/-- The data of a cell of a row. -/
lemma rowCellData {x : ℕ → X × X} (hx : CloseT r x) {R : Row} {u : Bool} {t A B C : ℝ}
    {co : List (ℕ × ℝ)} {y1 y2 : X} (hT : u = true → TgtAt R.T z t A B C) (hco : CoAt R z co)
    (hy1 : ‖y1‖ ≤ 4 / 10 ^ 8) (hy2 : ‖y2‖ ≤ 4 / 10 ^ 8) {cn rn : ℕ} (hrc : rn ≤ cn)
    (hrn : rn ≤ 1024) (hcn : cn ≤ 276 * 8192) :
    CellData (rowF u t A B C x co y1 y2) ((cn : ℝ) / 8192) ((rn : ℝ) / 8192)
      (rowJet R u (fundJets (mkTEnv q r) cn rn KU)
        (if u then tgtJet R.T cn rn KU else #[]) KU)
      (memo KU fun k => (tauY * aget (hUnit cn rn KU) k).hi)
      (rowRem R u (fundRem (mkTEnv q r) cn rn KU) cn rn KU) KU := by
  have hKU : KU = 16 := rfl
  set c : ℝ := (cn : ℝ) / 8192 with hc
  set ρ : ℝ := (rn : ℝ) / 8192 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hrc' : ((cn - rn : ℕ) : ℝ) / 8192 = c - ρ := by
    rw [Nat.cast_sub hrc, hc, hρ]; ring
  constructor
  · intro k hk
    refine ⟨((if u then tgJ t A B C k c else 0) + combJ x co k c) * ρ ^ k, ?_, ?_⟩
    · unfold rowJet
      rw [aget_memo _ hk]
      refine TM.mem_coll hz ?_
      have hJ : ∀ f < 30, (aget (fundJets (mkTEnv q r) cn rn KU) (KU * f + k)).Mem
          (HJ (fundP x f) (fundQ x f) k c * ρ ^ k) := fun f hf =>
        mem_fundJets ok hx hf hcn (by omega) (by omega) hk (Or.inr hrn)
      have h0 : (if u then aget (if u then tgtJet R.T cn rn KU else #[]) k
          else TM.const RB.zero).Mem z ((if u then tgJ t A B C k c else 0) * ρ ^ k) := by
        cases u
        · simpa using TM.mem_const (z := z) RB.mem_zero
        · simpa using mem_tgtJet hz (hT rfl) (cn := cn) (rn := rn) hk
      have h1 := foldl_TM (z := z) hco
        (fun f => aget (fundJets (mkTEnv q r) cn rn KU) (KU * f + k)) _ hJ _ _ h0
      convert h1 using 1
      rw [add_mul]
      congr 1
      unfold combJ
      rw [← List.sum_map_mul_right]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      ring
    · rw [aget_memo _ hk]
      have e : rowF u t A B C x co y1 y2 k c * ρ ^ k -
          ((if u then tgJ t A B C k c else 0) + combJ x co k c) * ρ ^ k =
          HJ (positiveData y1) (positiveData y2) k c * ρ ^ k := by unfold rowF; ring
      rw [e]
      exact abs_le_hi (RB.mem_mul mem_tauY (mem_hUnit hk (by omega)))
        (HJ_positive_bound hy1 hy2 k hc0 hρ0)
  · intro s hs
    have hs0 : 0 ≤ s := by
      have : 0 ≤ c - ρ := by rw [← hrc']; positivity
      exact this.trans hs.1
    choose w hw1 hw2 using fun (f : ℕ) (hf : f < 30) =>
      mem_fundRem (q := q) hx (cn := cn) (rn := rn) (K' := KU) hf (by omega)
    set w' : ℕ → ℝ := fun f => if hf : f < 30 then w f hf else 0 with hw'
    have hB1 : ∀ f < 30, (aget (fundRem (mkTEnv q r) cn rn KU) f).Mem (w' f) := by
      intro f hf; rw [hw']; dsimp only; rw [dif_pos hf]; exact hw1 f hf
    have hB2 : ∀ f < 30, |HJ (fundP x f) (fundQ x f) KU s| * ρ ^ KU ≤ w' f := by
      intro f hf; rw [hw']; dsimp only; rw [dif_pos hf]
      exact hw2 f hf s (by rw [hrc']; exact hs.1)
    obtain ⟨bT, hbT, hbT2⟩ : ∃ b : ℝ, (if u then tgtRem R.T cn rn KU else RB.zero).Mem b ∧
        |(if u then tgJ t A B C KU s else 0)| * ρ ^ KU ≤ b := by
      cases u
      · exact ⟨0, by simpa using RB.mem_zero, by simp⟩
      · obtain ⟨b, h1, h2⟩ := tgtRem_bound hz (hT rfl) (cn := cn) (rn := rn) (K := KU)
          (by omega) (by omega)
        have h3 : |s - (cn : ℝ) / 8192| ≤ (rn : ℝ) / 8192 := by
          rw [abs_le]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact ⟨b, by simpa using h1, by simpa using h2 s h3⟩
    have hsum := foldl_abs hz (hco : List.Forall₂ _ R.co co)
      (fun f => aget (fundRem (mkTEnv q r) cn rn KU) f) w' hB1 _ _ hbT
    have hU := mem_hUnit (cn := cn - rn) (rn := rn) (K' := KU + 1) (k := KU) (by omega) (by omega)
    have hm := RB.mem_add hsum (RB.mem_mul mem_tauY hU)
    have h1 := (abs_comb_le x (coAt_lt hco) KU s (ρ ^ KU) w' hB2).resolve_right
      (not_lt.mpr (pow_nonneg hρ0 KU))
    have h2 := HJ_positive_bound hy1 hy2 KU hs0 hρ0
    rw [abs_mul, abs_of_nonneg (pow_nonneg hρ0 KU)] at h2
    have h3 := mul_le_mul_of_nonneg_left (hU_antitone KU hρ0
      (show ((cn - rn : ℕ) : ℝ) / 8192 ≤ s by rw [hrc']; exact hs.1))
      (show (0 : ℝ) ≤ 4 / 10 ^ 8 by norm_num)
    have hfin : |rowF u t A B C x co y1 y2 KU s| * ρ ^ KU ≤
        bT + absComb co w' + 4 / 10 ^ 8 * LJCheck.hU KU (((cn - rn : ℕ) : ℝ) / 8192) ((rn : ℝ) / 8192) := by
      unfold rowF
      refine (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)) (pow_nonneg hρ0 KU)).trans ?_
      rw [add_mul, add_mul]
      exact add_le_add (add_le_add hbT2 h1) (h2.trans h3)
    have hnn : 0 ≤ |rowF u t A B C x co y1 y2 KU s| * ρ ^ KU :=
      mul_nonneg (abs_nonneg _) (pow_nonneg hρ0 KU)
    have h := abs_le_hi hm (y := |rowF u t A B C x co y1 y2 KU s| * ρ ^ KU)
      (by rw [abs_of_nonneg hnn]; exact hfin)
    rw [abs_of_nonneg hnn] at h
    unfold rowRem
    exact h

end sound

end LJCheck
