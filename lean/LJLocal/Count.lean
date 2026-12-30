import LJLocal.Field
import LJLocal.StatementExact

/-!
# Counting non-hexagonal and defective points with explicit constants

Lemma 7.4 and Theorem 1.4 with the constants of the paper, for free, frozen and periodic
configurations at the same time.
-/

open Filter Topology
open scoped Real ENNReal

namespace LJ.Local

open LJ

section

variable {G κ : Type} [Group G] [MulAction G κ] {D : LocalData} {C : Conf G κ}

/-! ### Counting -/

lemma cnt_near_A : C.cnt {i | i ∉ Aset D.toAuxData C eta0 ∧
    ∃ k ∈ Aset D.toAuxData C eta0, ‖C.y k - C.y i‖ ^ 2 ≤ 51 / 50 * aLJ ^ 2} ≤
      6 * C.cnt (Aset D.toAuxData C eta0) := by
  refine C.cnt_le_mul (r := fun i k => ‖C.y k - C.y i‖ ^ 2 ≤ 51 / 50 * aLJ ^ 2)
    (fun g i => ?_) (mem_Aset_smul _ _ _) (fun g i j => by rw [C.sub_smul])
    (fun i hi => hi.2) (fun j hj T hT => ?_)
  · rw [Set.mem_setOf_eq, Set.mem_setOf_eq, mem_Aset_smul]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨k, hk, h⟩
      refine ⟨g⁻¹ • k, (mem_Aset_smul _ _ _ _ _).mpr hk, ?_⟩
      rwa [← C.sub_smul g, smul_inv_smul]
    · rintro ⟨k, hk, h⟩
      exact ⟨g • k, (mem_Aset_smul _ _ _ _ _).mpr hk, by rwa [C.sub_smul]⟩
  · have hne : ∀ i ∈ T, j ≠ i := fun i hi e => (hT i hi).1.1 (e ▸ hj)
    have h := card_first T C.y (sep_finset fun i hi => (hT i hi).1.1) (C.y j)
      (fun i hi => by
        have := d0_le_iff.mp (sep_of_notMem (hT i hi).1.1 (hne i hi))
        rwa [norm_sub_rev] at this)
      (fun i hi => by have := (hT i hi).2; rwa [norm_sub_rev] at this)
    exact_mod_cast h

open Classical in
lemma sum_Bf_le : ∑' i : C.rep, (if i.1 ∈ Y1 D C then Bf D C i.1 else 0) ≤
    ENNReal.ofReal 1.884 * C.cnt (Aset D.toAuxData C eta0) := by
  set A := Aset D.toAuxData C eta0 with hA
  set f : κ → κ → ℝ≥0∞ := fun i k =>
    if i ∈ Y1 D C ∧ k ∈ A ∧ 298 / 100 * aLJ ^ 2 ≤ ‖C.y k - C.y i‖ ^ 2 then
      ENNReal.ofReal |V ‖C.y k - C.y i‖| else 0 with hf
  have hinv : ∀ (g : G) i k, f (g • i) (g • k) = f i k := by
    intro g i k
    simp only [hf, hA, mem_Y1_smul, mem_Aset_smul, C.sub_smul]
  have h1 : ∀ i : C.rep, (if i.1 ∈ Y1 D C then Bf D C i.1 else 0) = ∑' k, f i.1 k := by
    intro i
    by_cases hi : i.1 ∈ Y1 D C
    · rw [if_pos hi]; unfold Bf
      refine tsum_congr fun k => ?_
      simp only [hf, hi, true_and, hA]
    · rw [if_neg hi]
      refine (ENNReal.tsum_eq_zero.mpr fun k => ?_).symm
      simp only [hf, hi, false_and, if_false]
  rw [tsum_congr h1, C.mass_transport f hinv]
  unfold Conf.cnt
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases hk : k.1 ∈ A
  · rw [if_pos hk, mul_one, ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun T => ?_
    simp only [hf, hk, true_and]
    rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
    refine ENNReal.ofReal_le_ofReal ?_
    set T' := T.filter fun i => i ∈ Y1 D C ∧ 298 / 100 * aLJ ^ 2 ≤ ‖C.y k.1 - C.y i‖ ^ 2
    have hT' : ∀ i ∈ T', i ∈ Y1 D C ∧ 298 / 100 * aLJ ^ 2 ≤ ‖C.y k.1 - C.y i‖ ^ 2 :=
      fun i hi => (Finset.mem_filter.mp hi).2
    have h := tail_M2 T' C.y (sep_finset fun i hi => (hT' i hi).1.1) (C.y k.1)
      (fun i hi => by rw [norm_sub_rev]; exact (hT' i hi).2)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h
    rw [norm_sub_rev]
  · rw [if_neg hk, mul_zero]
    refine le_of_eq (ENNReal.tsum_eq_zero.mpr fun i => ?_)
    simp only [hf, hk, false_and, and_false, if_false]

lemma cnt_field {δ : ℝ} (E : ExcessSys D.toAuxData C δ) :
    C.cnt {i | i ∈ Y1 D C ∧ 6 / 100 ≤ GE D.toAuxData C i} ≤
      ENNReal.ofReal (442 / 0.0036 * E.Psi) := by
  refine C.cnt_le_of_card fun S hS => ?_
  have h1 := E.sieve S 442 (by norm_num) fun i _ T hT => by
    refine sum_abs_hf_le D T C.y (sep_finset (D := D) fun k hk => ?_) (C.y i.1)
    obtain ⟨g, j, hj, rfl⟩ := hT k hk
    exact ((mem_Y1_smul g j.1).mpr (hS j hj).1).1
  have h2 := Finset.card_nsmul_le_sum S (fun i => GE D.toAuxData C i.1 ^ 2) 0.0036 fun i hi => by
    have := pow_le_pow_left₀ (by norm_num) (hS i hi).2 2
    norm_num at this ⊢; linarith
  rw [nsmul_eq_mul] at h2
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
  exact h2.trans h1

/-- The total defect, as a real number. -/
lemma ExcessSys.exists_phi {δ : ℝ} (E : ExcessSys D.toAuxData C δ) :
    ∃ p : ℝ, 0 ≤ p ∧ p + E.Psi ≤ 2 * δ ∧ 0 ≤ δ ∧ ∀ η : ℝ, 0 < η →
      C.cnt (Aset D.toAuxData C η) ≤ ENNReal.ofReal (p / η) := by
  set Φ := ∑' i : C.rep, phiE D.toAuxData C i.1 with hΦ
  have h1 := E.ident
  rw [← hΦ] at h1
  have hfin : Φ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans h1)
  have hp : ENNReal.ofReal Φ.toReal = Φ := ENNReal.ofReal_toReal hfin
  have hp0 : 0 ≤ Φ.toReal := ENNReal.toReal_nonneg
  rw [← hp, ← ENNReal.ofReal_add hp0 E.Psi_nonneg] at h1
  have hδ : Φ.toReal + E.Psi ≤ 2 * δ ∧ 0 ≤ δ :=
    ⟨(ENNReal.ofReal_le_ofReal_iff (by linarith [E.excess_nonneg])).mp h1, E.excess_nonneg⟩
  refine ⟨Φ.toReal, hp0, hδ.1, hδ.2, fun η hη => ?_⟩
  have h2 : ENNReal.ofReal η * C.cnt (Aset D.toAuxData C η) ≤ Φ :=
    C.cnt_mul_le_tsum fun i hi => hi
  rw [ENNReal.ofReal_div_of_pos hη, hp]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hη).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h2

/-- Lemma 7.4 for `(12,6)`: at most `4.01e7 δ` points are not `1/50`-hexagonal. -/
theorem cnt_nonhex {δ : ℝ} (E : ExcessSys D.toAuxData C δ) :
    C.cnt {i | ¬ Hexagonal (1 / 50) C.y i} ≤ ENNReal.ofReal (4.01e7 * δ) := by
  classical
  obtain ⟨p, hp0, hpδ, hδ, hA⟩ := E.exists_phi
  have hA0 := hA eta0 eta0_pos
  set A := Aset D.toAuxData C eta0 with hAdef
  set a := p / eta0 with ha
  have ha0 : 0 ≤ a := div_nonneg hp0 eta0_pos.le
  set P1 : Set κ := {i | i ∉ A ∧ ∃ k ∈ A, ‖C.y k - C.y i‖ ^ 2 ≤ 51 / 50 * aLJ ^ 2} with hP1
  set P2 : Set κ := {i | i ∈ Y1 D C ∧ ENNReal.ofReal (3 / 100) ≤ Bf D C i} with hP2
  set P3 : Set κ := {i | i ∈ Y1 D C ∧ 6 / 100 ≤ GE D.toAuxData C i} with hP3
  have hsub : {i | ¬ Hexagonal (1 / 50) C.y i} ⊆ (A ∪ P1) ∪ (P2 ∪ P3) := by
    intro i hi
    by_cases h1 : i ∈ A
    · exact Or.inl (Or.inl h1)
    by_cases h2 : ∃ k ∈ A, ‖C.y k - C.y i‖ ^ 2 ≤ 51 / 50 * aLJ ^ 2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    push Not at h2
    have hY : i ∈ Y1 D C := ⟨h1, h2⟩
    by_cases h3 : ENNReal.ofReal (3 / 100) ≤ Bf D C i
    · exact Or.inr (Or.inl ⟨hY, h3⟩)
    · exact Or.inr (Or.inr ⟨hY, field_large E hY hi (not_le.mp h3)⟩)
  have c1 : C.cnt P1 ≤ ENNReal.ofReal (6 * a) := by
    refine cnt_near_A.trans ((mul_le_mul_right hA0 _).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
  have c2 : C.cnt P2 ≤ ENNReal.ofReal (62.8 * a) := by
    have h1 : ENNReal.ofReal (3 / 100) * C.cnt P2 ≤ ENNReal.ofReal (1.884 * a) := by
      have h2 := C.cnt_mul_le_tsum (P := P2) (c := ENNReal.ofReal (3 / 100))
        (f := fun i => if i ∈ Y1 D C then Bf D C i else 0)
        (fun i hi => by rw [if_pos hi.1]; exact hi.2)
      refine h2.trans (sum_Bf_le.trans ((mul_le_mul_right hA0 _).trans (le_of_eq ?_)))
      rw [ENNReal.ofReal_mul (by norm_num)]
    have e : ENNReal.ofReal (62.8 * a) = ENNReal.ofReal (1.884 * a) / ENNReal.ofReal (3 / 100) := by
      rw [← ENNReal.ofReal_div_of_pos (by norm_num)]; congr 1; ring
    rw [e, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h1
  have c3 : C.cnt P3 ≤ ENNReal.ofReal (442 / 0.0036 * E.Psi) := cnt_field E
  have hPs := E.Psi_nonneg
  refine (C.cnt_mono hsub).trans ((C.cnt_union_le _ _).trans ((add_le_add
    ((C.cnt_union_le _ _).trans (add_le_add hA0 c1))
    ((C.cnt_union_le _ _).trans (add_le_add c2 c3))).trans ?_))
  rw [← ENNReal.ofReal_add ha0 (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : a = p * (1000000000 / 3497) := by rw [ha, eta0]; field_simp
  rw [e]
  norm_num
  linarith

/-- Refinement of hexagonal points: only edge lengths in the first shell matter. -/
theorem cnt_hex_refine {τ : ℝ} {A : Set κ} (hAi : ∀ (g : G) i, g • i ∈ A ↔ i ∈ A)
    (hpair : ∀ i k, k ≠ i → |‖C.y k - C.y i‖ ^ 2 - aLJ ^ 2| ≤ 1 / 50 * aLJ ^ 2 →
      ¬ |‖C.y k - C.y i‖ ^ 2 - aLJ ^ 2| ≤ τ * aLJ ^ 2 → i ∈ A) :
    C.cnt {i | ¬ Hexagonal τ C.y i} ≤
      C.cnt {i | ¬ Hexagonal (1 / 50) C.y i} + (C.cnt A + 6 * C.cnt A) := by
  classical
  have ha2 : 0 < aLJ ^ 2 := pow_pos aLJ_pos 2
  set P1 : Set κ := {i | Hexagonal (1 / 50) C.y i ∧
    ∃ k ∈ A, k ≠ i ∧ ‖C.y k - C.y i‖ ^ 2 ≤ 51 / 50 * aLJ ^ 2} with hP1
  have hsub : {i | ¬ Hexagonal τ C.y i} ⊆ {i | ¬ Hexagonal (1 / 50) C.y i} ∪ (A ∪ P1) := by
    intro i hi
    by_cases h : Hexagonal (1 / 50) C.y i
    swap
    · exact Or.inl h
    refine Or.inr ?_
    obtain ⟨ν, hν⟩ := id h
    by_cases hlen : ∀ k, |‖C.y (ν k) - C.y i‖ ^ 2 - aLJ ^ 2| ≤ τ * aLJ ^ 2
    swap
    · push Not at hlen
      obtain ⟨k, hk⟩ := hlen
      exact Or.inl (hpair i _ (hν.ne k) (hν.len k) (not_le.mpr hk))
    by_cases hside : ∀ k, |‖C.y (ν (k + 1)) - C.y (ν k)‖ ^ 2 - aLJ ^ 2| ≤ τ * aLJ ^ 2
    · exact absurd ⟨ν, hν.ne, hν.cover, hlen, hside, hν.ccw⟩ hi
    push Not at hside
    obtain ⟨k, hk⟩ := hside
    refine Or.inr ⟨h, ν k, ?_, hν.ne k, ?_⟩
    · refine hpair (ν k) (ν (k + 1)) (fun e => ?_) (hν.side k) (not_le.mpr hk)
      have := hν.ccw k
      rw [e, cross] at this
      linarith
    · linarith [(abs_le.mp (hν.len k)).2]
  have c1 : C.cnt P1 ≤ 6 * C.cnt A := by
    refine C.cnt_le_mul (r := fun i k => k ≠ i ∧ ‖C.y k - C.y i‖ ^ 2 ≤ 51 / 50 * aLJ ^ 2)
      (fun g i => ?_) (hAi)
      (fun g i j => by rw [C.sub_smul, Ne, smul_left_cancel_iff])
      (fun i hi => hi.2) (fun j hj T hT => ?_)
    · rw [hP1, Set.mem_setOf_eq, Set.mem_setOf_eq, hexagonal_smul]
      refine and_congr_right fun _ => ⟨?_, ?_⟩
      · rintro ⟨k, hk, h0, h⟩
        refine ⟨g⁻¹ • k, (hAi _ _).mpr hk, fun e => h0 ?_, ?_⟩
        · rw [← e, smul_inv_smul]
        · rwa [← C.sub_smul g, smul_inv_smul]
      · rintro ⟨k, hk, h0, h⟩
        exact ⟨g • k, (hAi _ _).mpr hk,
          fun e => h0 (MulAction.injective g e), by rwa [C.sub_smul]⟩
    · have hd : ∀ i ∈ T, ∀ k, k ≠ i → 49 / 50 * aLJ ^ 2 ≤ ‖C.y k - C.y i‖ ^ 2 := by
        intro i hi k hk
        obtain ⟨ν, hν⟩ := (hT i hi).1.1
        exact hν.le_dist le_rfl hk
      have h := card_first T C.y (fun i _ l hl hil => d0_le_iff.mpr (hd l hl i hil)) (C.y j)
        (fun i hi => by rw [norm_sub_rev]; exact hd i hi j (hT i hi).2.1)
        (fun i hi => by rw [norm_sub_rev]; exact (hT i hi).2.2)
      exact_mod_cast h
  exact (C.cnt_mono hsub).trans ((C.cnt_union_le _ _).trans (add_le_add le_rfl
    ((C.cnt_union_le _ _).trans (add_le_add le_rfl c1))))

/-- Not `τ`-hexagonal points, `τ ≤ 1/50`. -/
theorem cnt_nonhex_tau {δ τ : ℝ} (E : ExcessSys D.toAuxData C δ) (hτ0 : 0 < τ)
    (hτ : τ ≤ 1 / 50) :
    C.cnt {i | ¬ Hexagonal τ C.y i} ≤ ENNReal.ofReal ((4.01e7 + 3 * (τ ^ 2)⁻¹) * δ) := by
  classical
  have ha2 : 0 < aLJ ^ 2 := pow_pos aLJ_pos 2
  obtain ⟨p, hp0, hpδ, hδ, hA⟩ := E.exists_phi
  set ητ : ℝ := 47 / 10 * τ ^ 2 with hητ
  have hη0 : 0 < ητ := by positivity
  have hA0 := hA ητ hη0
  set A := Aset D.toAuxData C ητ with hAdef
  -- a pair with `τ < |s - 1| ≤ 1/50` puts both points into `A`
  have hpair : ∀ i k, k ≠ i → |‖C.y k - C.y i‖ ^ 2 - aLJ ^ 2| ≤ 1 / 50 * aLJ ^ 2 →
      ¬ |‖C.y k - C.y i‖ ^ 2 - aLJ ^ 2| ≤ τ * aLJ ^ 2 → i ∈ A := by
    intro i k hk h1 h2
    refine mem_Aset_of_wf hk ?_
    rw [wf_eq, norm_sub_rev]
    set r := ‖C.y k - C.y i‖ ^ 2
    have e : r / aLJ ^ 2 - 1 = (r - aLJ ^ 2) / aLJ ^ 2 := by rw [sub_div, div_self ha2.ne']
    have e1 : |r / aLJ ^ 2 - 1| = |r - aLJ ^ 2| / aLJ ^ 2 := by
      rw [e, abs_div, abs_of_pos ha2]
    refine le_trans ?_ (D.n2 _ (by rw [e1, div_le_iff₀ ha2]; exact h1))
    rw [hητ]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← sq_abs (r / aLJ ^ 2 - 1)]
    refine pow_le_pow_left₀ hτ0.le ?_ 2
    rw [e1, le_div_iff₀ ha2]
    exact (not_le.mp h2).le
  have c2 : 6 * C.cnt A ≤ ENNReal.ofReal (6 * (p / ητ)) := by
    refine (mul_le_mul_right hA0 _).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hq0 : 0 ≤ p / ητ := div_nonneg hp0 hη0.le
  refine (cnt_hex_refine (mem_Aset_smul _ _ _) hpair).trans
    ((add_le_add (cnt_nonhex E) (add_le_add hA0 c2)).trans ?_)
  rw [← ENNReal.ofReal_add hq0 (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : p / ητ = p * (10 / 47) * (τ ^ 2)⁻¹ := by rw [hητ]; field_simp
  have ht : 0 ≤ (τ ^ 2)⁻¹ := by positivity
  have h1 : p * (10 / 47) + 6 * (p * (10 / 47)) ≤ 3 * δ := by linarith [E.Psi_nonneg]
  have h2 := mul_le_mul_of_nonneg_right h1 ht
  rw [e]
  linarith

lemma nuR_pos {R : ℝ} (hR : 0 < R) : 0 < nuR R :=
  Nat.ceil_pos.mpr (by have := aLJ_pos; positivity)

lemma tauR_pos {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) : 0 < tauR R ε := by
  have ha := aLJ_pos
  have hn : (0 : ℝ) < nuR R := by exact_mod_cast nuR_pos hR
  exact lt_min (by norm_num) (by positivity)

lemma Creg_pos (R ε : ℝ) : 0 < Creg R ε := by
  unfold Creg
  have : 0 ≤ (tauR R ε ^ 2)⁻¹ := by positivity
  positivity

/-- Defective points are near points which are not hexagonal. -/
theorem cnt_defective_le {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hεa : ε ≤ aLJ / 4) :
    C.cnt {i | ¬ Good R ε C.y i} ≤ C.cnt {i | ¬ Hexagonal (tauR R ε) C.y i} +
      ENNReal.ofReal ((1 + 2.1 * (nuR R : ℝ)) ^ 2) *
        C.cnt {i | ¬ Hexagonal (tauR R ε) C.y i} := by
  classical
  have ha := aLJ_pos
  set n := nuR R with hn
  set τ := tauR R ε with hτ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast nuR_pos hR
  have hτ0 : 0 < τ := tauR_pos hR hε
  have hτ1 : τ ≤ 1 / 50 := min_le_left _ _
  have hτ2 : 11 * aLJ * τ * (n : ℝ) ^ 2 ≤ ε := by
    have h : τ ≤ ε / (11 * aLJ * (n : ℝ) ^ 2) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  set N : Set κ := {i | ¬ Hexagonal τ C.y i} with hN
  set P : Set κ := {i | Hexagonal τ C.y i ∧
    ∃ k ∈ N, ‖C.y k - C.y i‖ ≤ 103 / 100 * n * aLJ} with hP
  have hsub : {i | ¬ Good R ε C.y i} ⊆ N ∪ P := by
    intro i hi
    by_cases h : Hexagonal τ C.y i
    swap
    · exact Or.inl h
    refine Or.inr ⟨h, ?_⟩
    by_contra hcon
    push Not at hcon
    refine hi (good_of_hexagonal hτ1 hR.le (Nat.le_ceil _) hτ2 hεa fun j hj => ?_)
    by_contra hj'
    exact absurd hj (not_le.mpr (hcon j hj'))
  set M : ℝ := (1 + 2.1 * (n : ℝ)) ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  have c1 : C.cnt P ≤ ENNReal.ofReal M * C.cnt N := by
    refine C.cnt_le_mul (r := fun i k => ‖C.y k - C.y i‖ ≤ 103 / 100 * n * aLJ)
      (fun g i => ?_) (fun g i => not_congr (hexagonal_smul C τ g i))
      (fun g i j => by rw [C.sub_smul]) (fun i hi => hi.2) (fun j _ T hT => ?_)
    · rw [hP, Set.mem_setOf_eq, Set.mem_setOf_eq, hexagonal_smul]
      refine and_congr_right fun _ => ⟨?_, ?_⟩
      · rintro ⟨k, hk, h⟩
        refine ⟨g⁻¹ • k, (not_congr (hexagonal_smul C τ g⁻¹ k)).mpr hk, ?_⟩
        rwa [← C.sub_smul g, smul_inv_smul]
      · rintro ⟨k, hk, h⟩
        exact ⟨g • k, (not_congr (hexagonal_smul C τ g k)).mpr hk, by rwa [C.sub_smul]⟩
    · have hsep : Sep d0 C.y T := by
        intro i _ l hl hil
        obtain ⟨ν, hν⟩ := (hT l hl).1.1
        exact d0_le_iff.mpr (hν.le_dist hτ1 hil)
      have h := card_le_disc d0_pos (r := 103 / 100 * n * aLJ) (by positivity) T C.y hsep (C.y j)
        (fun i hi => by rw [norm_sub_rev]; exact (hT i hi).2)
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal (h.trans ?_)
      refine pow_le_pow_left₀ (by have := d0_pos; positivity) ?_ 2
      obtain ⟨r1, _⟩ := r0_bounds
      have e : 2 * (103 / 100 * n * aLJ) / d0 = 206 / 100 * n / r0 := by
        rw [d0]; field_simp; norm_num
      rw [e]
      have : 206 / 100 * (n : ℝ) / r0 ≤ 2.1 * n := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      linarith
  exact (C.cnt_mono hsub).trans ((C.cnt_union_le _ _).trans (add_le_add le_rfl c1))

/-- Theorem 1.4 with the explicit constant, for all three types of configurations. -/
theorem cnt_defective {δ R ε : ℝ} (E : ExcessSys D.toAuxData C δ) (hR : 0 < R) (hε : 0 < ε)
    (hεa : ε ≤ aLJ / 4) :
    C.cnt {i | ¬ Good R ε C.y i} ≤ ENNReal.ofReal (Creg R ε * δ) := by
  obtain ⟨p, hp0, hpδ, hδ, _⟩ := E.exists_phi
  have hB := cnt_nonhex_tau E (tauR_pos hR hε) (min_le_left _ _)
  set τ := tauR R ε with hτ
  set M : ℝ := (1 + 2.1 * (nuR R : ℝ)) ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  set K : ℝ := (4.01e7 + 3 * (τ ^ 2)⁻¹) * δ with hK
  have hK0 : 0 ≤ K := by positivity
  refine (cnt_defective_le hR hε hεa).trans ((add_le_add hB (mul_le_mul_right hB _)).trans ?_)
  rw [← ENNReal.ofReal_mul hM0, ← ENNReal.ofReal_add hK0 (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [Creg, ← hτ, hK, hM]; ring

end

end LJ.Local
