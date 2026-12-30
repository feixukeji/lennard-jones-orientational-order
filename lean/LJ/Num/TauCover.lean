import LJ.Num.TauRow

/-! Soundness of the adaptive cover (one-parameter family of profiles). -/

open Set
open scoped Real

namespace LJCheck

open OAI.SharpPlanar (Node X residues)

attribute [local irreducible] mkA6 kappaR zetaR memo mkCtx mkTEnv

/-- The parameters of a row at `z`. -/
structure RowAt (R : Row) (z t A B C : ℝ) (co : List (ℕ × ℝ)) (sl : ℝ) : Prop where
  T : R.hasT = true → TgtAt R.T z t A B C
  co : CoAt R z co
  slack : R.slack.Mem sl

/-- The outcome of the check in the given mode at the point `s`, for the function used there. -/
def RowGood1 (mode : ℕ) (R : Row) (F : ℕ → ℝ → ℝ) (sl s : ℝ) : Prop :=
  match mode with
  | 0 => if R.org = 0 then 0 < F 0 s
      else if R.org = 1 then 0 < F 1 s else -1000 < F 1 s
  | 1 => 0 < F 0 s
  | 2 => 0 < F 2 s
  | _ => if R.secT then 0 < F 2 s else sl < 2 * F 2 s

/-- The outcome of the check in the given mode at the point `s`. -/
def RowGood (mode : ℕ) (R : Row) (F : Bool → ℕ → ℝ → ℝ) (sl s : ℝ) : Prop :=
  RowGood1 mode R (F (useTgt mode R)) sl s

lemma rowLb_sound {mode cn rn : ℕ} {R : Row} {F : ℕ → ℝ → ℝ} (hJet : IsJetA F) {a : Array RB}
    {err : Array ℤ} {rem : ℤ} {sl : ℝ} (hsl : R.slack.Mem sl) (h0 : 0 < rn)
    (hD : CellData F ((cn : ℝ) / 8192) ((rn : ℝ) / 8192) a err rem KU)
    (h5 : 0 < rowLb mode R a err rem rn) {s : ℝ}
    (hs : s ∈ Icc ((cn : ℝ) / 8192 - (rn : ℝ) / 8192) ((cn : ℝ) / 8192 + (rn : ℝ) / 8192)) :
    RowGood1 mode R F sl s := by
  have hKU : KU = 16 := rfl
  have hρ : (0 : ℝ) < (rn : ℝ) / 8192 := by
    have : (0 : ℝ) < rn := by exact_mod_cast h0
    positivity
  have p : (0 : ℝ) < 2 ^ 80 := by positivity
  have hV := lbVal_le hJet hρ (by omega) hD hs
  have hDer := lbDeriv_le hJet hρ (by omega) hD hs
  have hSec := lbSecond_le hJet hρ (by omega) hD hs
  have pos1 : ∀ {n : ℤ} {v : ℝ}, 0 < n → (n : ℝ) ≤ v * 2 ^ 80 → 0 < v := by
    intro n v hn hv
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact pos_of_mul_pos_left (this.trans_le hv) p.le
  rcases mode with _ | _ | _ | m
  · change 0 < (if R.org = 0 then lbVal a err rem KU
      else if R.org = 1 then lbDeriv a err rem KU
      else lbDeriv a err rem KU + (RB.ofFrac ((1000 * rn : ℕ) : ℤ) 8192).lo) at h5
    change (if R.org = 0 then 0 < F 0 s else if R.org = 1 then 0 < F 1 s else -1000 < F 1 s)
    split_ifs at h5 ⊢ with g1 g2
    · exact pos1 h5 hV
    · exact pos_of_mul_pos_left (pos1 h5 hDer) hρ.le
    · have hm : (RB.ofFrac ((1000 * rn : ℕ) : ℤ) 8192).Mem (((1000 * rn : ℕ) : ℝ) / 8192) :=
        mem_frac8192 (1000 * rn)
      have hl := RB.lo_le hm
      have h6 : ((lbDeriv a err rem KU + (RB.ofFrac ((1000 * rn : ℕ) : ℤ) 8192).lo : ℤ) : ℝ) ≤
          ((F 1 s + 1000) * ((rn : ℝ) / 8192)) * 2 ^ 80 := by
        rw [Int.cast_add]
        refine (add_le_add hDer hl).trans (le_of_eq ?_)
        push_cast; ring
      have h7 := pos_of_mul_pos_left (pos1 h5 h6) hρ.le
      linarith
  · exact pos1 h5 hV
  · change 0 < lbSecond a err rem KU at h5
    change 0 < F 2 s
    have h6 := pos_of_mul_pos_left (pos1 h5 hSec) (mul_pos hρ hρ).le
    linarith
  · change 0 < (if R.secT then lbSecond a err rem KU else lbSecond a err rem KU -
      (R.slack * (RB.ofFrac (rn : ℤ) 8192 * RB.ofFrac (rn : ℤ) 8192)).hi) at h5
    change (if R.secT then 0 < F 2 s else sl < 2 * F 2 s)
    split_ifs at h5 ⊢ with g1
    · have h6 := pos_of_mul_pos_left (pos1 h5 hSec) (mul_pos hρ hρ).le
      linarith
    · have hm := RB.mem_mul hsl (RB.mem_mul (mem_frac8192 rn) (mem_frac8192 rn))
      have hl := RB.le_hi hm
      have h8 : (0 : ℝ) < ((lbSecond a err rem KU -
          (R.slack * (RB.ofFrac (rn : ℤ) 8192 * RB.ofFrac (rn : ℤ) 8192)).hi : ℤ) : ℝ) := by
        exact_mod_cast h5
      rw [Int.cast_sub] at h8
      have hl' : sl * ((rn : ℝ) / 8192 * ((rn : ℝ) / 8192)) * 2 ^ 80 ≤
        ((R.slack * (RB.ofFrac (rn : ℤ) 8192 * RB.ofFrac (rn : ℤ) 8192)).hi : ℝ) := hl
      have h9 : (0 : ℝ) < (2 * F 2 s - sl) *
          ((rn : ℝ) / 8192 * ((rn : ℝ) / 8192) * 2 ^ 80) := by
        have e : (2 * F 2 s - sl) * ((rn : ℝ) / 8192 * ((rn : ℝ) / 8192) * 2 ^ 80) =
            2 * F 2 s * ((rn : ℝ) / 8192 * ((rn : ℝ) / 8192)) * 2 ^ 80 -
              sl * ((rn : ℝ) / 8192 * ((rn : ℝ) / 8192)) * 2 ^ 80 := by ring
        rw [e]; linarith
      have h10 := pos_of_mul_pos_left h9 (mul_pos (mul_pos hρ hρ) p).le
      linarith

lemma useTgt_hasT {mode : ℕ} {R : Row} (h : useTgt mode R = true) : R.hasT = true := by
  unfold useTgt at h
  rw [Bool.and_eq_true] at h
  exact h.1

section sound

variable {q : Quad} {r : Array (Coef × Coef)} (ok : TEnvOk q r) {z : ℝ} (hz : |z| ≤ 1)
  {x : ℕ → X × X} (hx : CloseT r x) {rows : List Row} {R : Row} (hR : R ∈ rows)
  {t A B C sl : ℝ} {co : List (ℕ × ℝ)} (hrow : RowAt R z t A B C co sl) {y1 y2 : X}
  (hy1 : ‖y1‖ ≤ 4 / 10 ^ 8) (hy2 : ‖y2‖ ≤ 4 / 10 ^ 8)

include ok hz hx hR hrow hy1 hy2

lemma cell_sound {mode cn rn : ℕ} (h : cellCheck (mkTEnv q r) rows mode cn rn = true) :
    rn ≤ cn ∧ 0 < rn ∧
    ∀ s ∈ Icc ((cn : ℝ) / 8192 - (rn : ℝ) / 8192) ((cn : ℝ) / 8192 + (rn : ℝ) / 8192),
      RowGood mode R (fun u => rowF u t A B C x co y1 y2) sl s := by
  unfold cellCheck at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h0, fun s hs => ?_⟩
  have h5 := h4 R hR
  unfold rowCheck at h5
  dsimp only at h5
  rw [decide_eq_true_iff] at h5
  have hD := rowCellData ok hz hx (R := R) (u := useTgt mode R) (t := t) (A := A) (B := B) (C := C)
    (co := co) (y1 := y1) (y2 := y2) (fun hu => hrow.T (useTgt_hasT hu)) hrow.co hy1 hy2 h1 h2
    (by omega)
  exact rowLb_sound (isJetA_rowF (useTgt mode R) t A B C x co y1 y2) hrow.slack h0 hD h5 hs

lemma tauReg_sound {mode : ℕ} :
    ∀ (f lo hi : ℕ), tauReg (mkTEnv q r) rows mode f lo hi = true →
      ∀ s ∈ Icc ((lo : ℝ) / 4096) ((hi : ℝ) / 4096),
        RowGood mode R (fun u => rowF u t A B C x co y1 y2) sl s := by
  intro f
  induction f with
  | zero => intro lo hi h; simp [tauReg] at h
  | succ f ih =>
    intro lo hi h s hs
    rw [tauReg, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨_, h⟩ | ⟨⟨_, h1⟩, h2⟩
    · obtain ⟨_, h0, hgood⟩ := cell_sound ok hz hx hR hrow hy1 hy2 h
      have hlh : lo ≤ hi := by omega
      refine hgood s ?_
      have e1 : ((lo + hi : ℕ) : ℝ) / 8192 - ((hi - lo : ℕ) : ℝ) / 8192 = (lo : ℝ) / 4096 := by
        rw [Nat.cast_add, Nat.cast_sub hlh]; ring
      have e2 : ((lo + hi : ℕ) : ℝ) / 8192 + ((hi - lo : ℕ) : ℝ) / 8192 = (hi : ℝ) / 4096 := by
        rw [Nat.cast_add, Nat.cast_sub hlh]; ring
      rw [e1, e2]; exact hs
    · rcases le_total s ((((lo + hi) / 2 : ℕ) : ℝ) / 4096) with hm | hm
      · exact ih _ _ h1 s ⟨hs.1, hm⟩
      · exact ih _ _ h2 s ⟨hm, hs.2⟩

end sound

/-! ### The cover, for an arbitrary property -/

/-- What the cover gives at `s`: the property for the values, or a neighbouring node with the
property for the second derivative on its whole cell. -/
def CoverG (Good : ℕ → ℝ → Prop) (s : ℝ) : Prop :=
  Good 1 s ∨ ∃ m : ℕ, 0 < m ∧ m % 12 ∈ residues ∧ |s - m| ≤ (tauRad m : ℝ) / 4096 ∧
    ∀ y : ℝ, |y - m| ≤ (tauRad m : ℝ) / 4096 → Good (if m = 1 then 2 else 3) y

/-- The property holds wherever the checker accepts. -/
def RegOk (E : TEnv) (rows : List Row) (Good : ℕ → ℝ → Prop) : Prop :=
  ∀ mode f lo hi : ℕ, tauReg E rows mode f lo hi = true →
    ∀ s ∈ Icc ((lo : ℝ) / 4096) ((hi : ℝ) / 4096), Good mode s

lemma tauCover_sound {E : TEnv} {rows : List Row} {Good : ℕ → ℝ → Prop}
    (hG : RegOk E rows Good) : ∀ (nodes : List ℕ) (prev stop : ℕ),
    (∀ m ∈ nodes, 0 < m ∧ m % 12 ∈ residues) → tauCover E rows prev nodes stop = true →
    ∀ s ∈ Icc ((prev : ℝ) / 4096) ((stop : ℝ) / 4096), CoverG Good s := by
  intro nodes
  induction nodes with
  | nil =>
    intro prev stop _ h s hs
    exact Or.inl (hG _ _ _ _ h s hs)
  | cons m rest ih =>
    intro prev stop hm h s hs
    rw [tauCover] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hreg, hnode⟩, hrest⟩ := h
    obtain ⟨hm0, hmr⟩ := hm m (by simp)
    have hrad : tauRad m ≤ 4096 * m := by unfold tauRad; split <;> omega
    have elo : ((4096 * m - tauRad m : ℕ) : ℝ) / 4096 = (m : ℝ) - (tauRad m : ℝ) / 4096 := by
      rw [Nat.cast_sub hrad]; push_cast; ring
    have ehi : ((4096 * m + tauRad m : ℕ) : ℝ) / 4096 = (m : ℝ) + (tauRad m : ℝ) / 4096 := by
      push_cast; ring
    rcases le_or_gt s (((4096 * m - tauRad m : ℕ) : ℝ) / 4096) with h1 | h1
    · exact Or.inl (hG _ _ _ _ hreg s ⟨hs.1, h1⟩)
    · rcases le_or_gt s (((4096 * m + tauRad m : ℕ) : ℝ) / 4096) with h2 | h2
      · refine Or.inr ⟨m, hm0, hmr, ?_, fun y hy => ?_⟩
        · rw [abs_le]
          rw [elo] at h1
          rw [ehi] at h2
          exact ⟨by linarith, by linarith⟩
        · refine hG _ _ _ _ hnode y ?_
          rw [elo, ehi]
          obtain ⟨h3, h4⟩ := abs_le.mp hy
          exact ⟨by linarith, by linarith⟩
      · exact ih _ _ (fun m' hm' => hm m' (by simp [hm'])) hrest s ⟨h2.le, hs.2⟩

/-! ### All chunks -/

/-- The outcomes of the checkers for the one-parameter family. -/
structure TauChecks (qs rs : String) : Prop where
  tail : tauTailOk rs = true
  origin : tauOrigin qs rs = true
  c0 : tauChunk qs rs 128 ((List.range' 0 5).map nodeNat) 43008 = true
  c1 : tauChunk qs rs 43008 ((List.range' 5 5).map nodeNat) 81920 = true
  c2 : tauChunk qs rs 81920 ((List.range' 10 5).map nodeNat) 120832 = true
  c3 : tauChunk qs rs 120832 ((List.range' 15 5).map nodeNat) 161792 = true
  c4 : tauChunk qs rs 161792 ((List.range' 20 5).map nodeNat) 204800 = true
  c5 : tauChunk qs rs 204800 ((List.range' 25 5).map nodeNat) 247808 = true
  c6 : tauChunk qs rs 247808 ((List.range' 30 5).map nodeNat) 288768 = true
  c7 : tauChunk qs rs 288768 ((List.range' 35 5).map nodeNat) 327680 = true
  c8 : tauChunk qs rs 327680 ((List.range' 40 5).map nodeNat) 366592 = true

section all

variable {qs rs : String} {Good : ℕ → ℝ → Prop}
  (hG : RegOk (mkTEnv (parseQuad qs) (parseRefT rs)) allRows Good)

include hG

lemma tauChunk_sound {prev stop : ℕ} {l : List ℕ}
    (h : tauChunk qs rs prev (l.map nodeNat) stop = true) :
    ∀ s ∈ Icc ((prev : ℝ) / 4096) ((stop : ℝ) / 4096), CoverG Good s := by
  unfold tauChunk at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  refine tauCover_sound hG _ _ _ ?_ h.2
  intro m hm
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
  exact nodeNat_isNode k

theorem cover_all (hc : TauChecks qs rs) {s : ℝ} (h1 : 1 / 32 ≤ s) (h2 : s ≤ 179 / 2) :
    CoverG Good s := by
  have go : ∀ {prev stop : ℕ} {l : List ℕ},
      tauChunk qs rs prev (l.map nodeNat) stop = true → (prev : ℝ) / 4096 ≤ s →
      s ≤ (stop : ℝ) / 4096 → CoverG Good s :=
    fun h a b => tauChunk_sound hG h s ⟨a, b⟩
  rcases le_total s (((43008 : ℕ) : ℝ) / 4096) with h | a0
  · exact go hc.c0 (by norm_num; linarith) h
  rcases le_total s (((81920 : ℕ) : ℝ) / 4096) with h | a1
  · exact go hc.c1 a0 h
  rcases le_total s (((120832 : ℕ) : ℝ) / 4096) with h | a2
  · exact go hc.c2 a1 h
  rcases le_total s (((161792 : ℕ) : ℝ) / 4096) with h | a3
  · exact go hc.c3 a2 h
  rcases le_total s (((204800 : ℕ) : ℝ) / 4096) with h | a4
  · exact go hc.c4 a3 h
  rcases le_total s (((247808 : ℕ) : ℝ) / 4096) with h | a5
  · exact go hc.c5 a4 h
  rcases le_total s (((288768 : ℕ) : ℝ) / 4096) with h | a6
  · exact go hc.c6 a5 h
  rcases le_total s (((327680 : ℕ) : ℝ) / 4096) with h | a7
  · exact go hc.c7 a6 h
  · exact go hc.c8 a7 (by norm_num; linarith)

theorem origin_all (hc : TauChecks qs rs) {s : ℝ} (h1 : 0 ≤ s) (h2 : s ≤ 1 / 32) : Good 0 s := by
  have h := hc.origin
  unfold tauOrigin at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  exact hG _ _ _ _ h.2 s ⟨by simpa using h1, by norm_num; linarith⟩

end all

/-! ### From the second derivative to the sign -/

lemma pos_of_second {F : ℕ → ℝ → ℝ} (hF : IsJetA F) {m ρ : ℝ} (h0 : F 0 m = 0) (h1 : F 1 m = 0)
    (h2 : ∀ y : ℝ, |y - m| ≤ ρ → 0 < F 2 y) {s : ℝ} (hs : |s - m| ≤ ρ) (hne : s ≠ m) :
    0 < F 0 s := by
  have hd0 : ∀ y, deriv (F 0) y = F 1 y := fun y => by
    rw [(hF 0 y).deriv]; norm_num
  have hd1 : ∀ y, deriv (F 1) y = 2 * F 2 y := fun y => by
    rw [(hF 1 y).deriv]; norm_num
  have c0 : Continuous (F 0) := continuous_iff_continuousAt.mpr fun y => (hF 0 y).continuousAt
  have c1 : Continuous (F 1) := continuous_iff_continuousAt.mpr fun y => (hF 1 y).continuousAt
  obtain ⟨g1, g2⟩ := abs_le.mp hs
  have hin : ∀ y ∈ Icc (m - ρ) (m + ρ), |y - m| ≤ ρ := fun y hy => by
    rw [abs_le]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans hs
  have mono1 : StrictMonoOn (F 1) (Icc (m - ρ) (m + ρ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) c1.continuousOn fun y hy => ?_
    rw [hd1]
    have := h2 y (hin y (interior_subset hy))
    linarith
  rcases lt_or_gt_of_ne hne with h | h
  · have anti : StrictAntiOn (F 0) (Icc s m) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) c0.continuousOn fun y hy => ?_
      rw [interior_Icc] at hy
      rw [hd0, ← h1]
      exact mono1 ⟨by linarith [hy.1], by linarith [hy.2]⟩ ⟨by linarith, by linarith⟩ hy.2
    have := anti (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
    rwa [h0] at this
  · have mono : StrictMonoOn (F 0) (Icc m s) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) c0.continuousOn fun y hy => ?_
      rw [interior_Icc] at hy
      rw [hd0, ← h1]
      exact mono1 ⟨by linarith, by linarith⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩ hy.1
    have := mono (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
    rwa [h0] at this

end LJCheck
