import LJLocal.SoftGap

/-! # Most particles are hexagonal, for bounded potentials -/

open MeasureTheory Filter Topology
open scoped Real

namespace LJ.Local

open LJ
open OAI.SharpPlanar (b b_pos hexNat firstShell Node)

namespace Soft

open Classical in
/-- Proposition H: all but `O(δ)` particles are approximately hexagonal. -/
theorem nonhex_le (D : Soft) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 20) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (x : Fin N → Plane), Function.Injective x →
      ((Finset.univ.filter fun i => ¬ IsHex δ x i).card : ℝ) ≤ K * excess D x := by
  have ha := aLJ_pos
  have ha2 : 0 < aLJ ^ 2 := by positivity
  obtain ⟨τ0, c, hτ0, hc, hgap⟩ := gap D hδ hδ1
  obtain ⟨CV, hCV, hV⟩ := abs_uz_le D
  obtain ⟨Ch, hCh, hh⟩ := abs_hf_le D
  obtain ⟨Kp, hKp, hsum3, htail, hcount⟩ := packing_all (show 0 < aLJ / 2 by positivity)
  set τ := min τ0 (1 / 2) with hτ
  have hτp : 0 < τ := lt_min hτ0 (by norm_num)
  set L : ℝ := max (2 * aLJ) (Real.sqrt (4 * CV * Kp / c)) with hL
  have hL2a : 2 * aLJ ≤ L := le_max_left _ _
  have hL0 : 0 ≤ L := le_trans (by positivity) hL2a
  have hLtail : CV * (Kp / (1 + L ^ 2)) ≤ c / 4 := by
    have h1 : 4 * CV * Kp / c ≤ L ^ 2 := by
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right (2 * aLJ)
        (Real.sqrt (4 * CV * Kp / c))) 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    rw [div_le_iff₀ hc] at h1
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set S : ℝ := max 1 (4 * L ^ 2 / aLJ ^ 2) with hS
  obtain ⟨η0, hη0, heta⟩ := eta_exists D hτp S
  set η := min η0 (c / 4) with hη
  have hηp : 0 < η := lt_min hη0 (by positivity)
  set M : ℝ := Kp * (1 + L ^ 2) ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨2 / η * (1 + M + 4 * CV * Kp / c) + 32 * (Ch * Kp) / c ^ 2, by positivity,
    fun N x hx => ?_⟩
  have hex0 := excess_nonneg D hx
  set A : Finset (Fin N) := Finset.univ.filter fun i => η ≤ phi D x i with hA
  set Y : Finset (Fin N) := Finset.univ.filter fun i => ∀ j ∈ A, L < ‖x j - x i‖ with hY
  have hAcard : (A.card : ℝ) ≤ 2 / η * excess D x := by
    have h1 : (A.card : ℝ) * η ≤ ∑ i ∈ A, phi D x i := by
      have := Finset.card_nsmul_le_sum A (phi D x) η (fun i hi => (Finset.mem_filter.mp hi).2)
      rwa [nsmul_eq_mul] at this
    have h2 : ∑ i ∈ A, phi D x i ≤ ∑ i, phi D x i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => phi_nonneg D hx i)
    have h3 := sum_phi_le D x
    rw [div_mul_eq_mul_div, le_div_iff₀ hηp]
    linarith
  -- separation away from `A`
  have hsep : ∀ i j, i ∉ A → i ≠ j → aLJ / 2 ≤ ‖x i - x j‖ := by
    intro i j hi hij
    have hpos : 0 < ‖x i - x j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => hij (hx e))
    set s := ‖x i - x j‖ ^ 2 / aLJ ^ 2 with hs
    have hs0 : 0 < s := by positivity
    have hs14 : 1 / 4 ≤ s := by
      by_cases h : s ≤ S
      · have hphi : phi D x i < η := by
          have := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          exact not_le.mp this
        have h1 := term_le_phi D hx hij.symm
        have e : uz D (x i - x j) = D.U s := uz_ne D (norm_pos_iff.mp hpos)
        rw [e] at h1
        obtain ⟨n, hn, h2⟩ := heta s hs0.le h (lt_of_le_of_lt h1
          (lt_of_lt_of_le hphi (min_le_left _ _)))
        have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have h4 := (abs_lt.mp h2).1
        have h5 : τ ≤ 1 / 2 := min_le_right _ _
        linarith
      · have : (1 : ℝ) ≤ S := le_max_left _ _
        linarith [not_le.mp h]
    refine (pow_le_pow_iff_left₀ (by positivity) hpos.le two_ne_zero).mp ?_
    rw [hs, le_div_iff₀ ha2] at hs14
    linarith [show (aLJ / 2) ^ 2 = 1 / 4 * aLJ ^ 2 by ring]
  have hsepset : ∀ T : Finset (Fin N), (∀ i ∈ T, i ∉ A) → Sep (aLJ / 2) x T :=
    fun T hT i hi j _ hij => hsep i j (hT i hi) hij
  have hYA : ∀ i ∈ Y, i ∉ A := by
    intro i hi hiA
    have := (Finset.mem_filter.mp hi).2 i hiA
    rw [sub_self, norm_zero] at this
    linarith
  -- the complement of `Y`
  have hYc : ((Finset.univ \ Y).card : ℝ) ≤ (1 + M) * A.card := by
    set F : Fin N → Finset (Fin N) := fun j =>
      Finset.univ.filter fun i => i ∉ A ∧ ‖x i - x j‖ ≤ L with hF
    have hsub : Finset.univ \ Y ⊆ A ∪ A.biUnion F := by
      intro i hi
      rw [Finset.mem_sdiff, hY, Finset.mem_filter] at hi
      by_cases hiA : i ∈ A
      · exact Finset.mem_union_left _ hiA
      have h1 : ¬ ∀ j ∈ A, L < ‖x j - x i‖ := fun h => hi.2 ⟨Finset.mem_univ _, h⟩
      push Not at h1
      obtain ⟨j, hj, h2⟩ := h1
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩)
      rw [hF, Finset.mem_filter, norm_sub_rev]
      exact ⟨Finset.mem_univ _, hiA, h2⟩
    have hFc : ∀ j ∈ A, ((F j).card : ℝ) ≤ M := by
      intro j _
      exact hcount (F j) x (hsepset _ (fun i hi => (Finset.mem_filter.mp hi).2.1)) (x j) L hL0
        (fun i hi => (Finset.mem_filter.mp hi).2.2)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := h1.trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    have h3 : ((Finset.univ \ Y).card : ℝ) ≤ A.card + ∑ j ∈ A, ((F j).card : ℝ) := by
      exact_mod_cast h2
    have h4 := Finset.sum_le_sum hFc
    rw [Finset.sum_const, nsmul_eq_mul] at h4
    linarith
  set Bf : Fin N → ℝ := fun i => ∑ j ∈ A.filter (fun j => L < ‖x j - x i‖), |uz D (x i - x j)|
    with hBf
  set TB := Y.filter fun i => c / 4 ≤ Bf i with hTB
  set TG := Y.filter fun i => c / 4 ≤ Gf D x i with hTG
  have hcover : (Finset.univ.filter fun i => ¬ IsHex δ x i) ⊆ (Finset.univ \ Y) ∪ TB ∪ TG := by
    intro i hi
    rw [Finset.mem_filter] at hi
    by_cases hiY : i ∈ Y
    swap
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiY⟩))
    suffices h : c / 4 ≤ Bf i ∨ c / 4 ≤ Gf D x i by
      rcases h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hiY, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiY, h⟩)
    have hYi := (Finset.mem_filter.mp hiY).2
    set near := Finset.univ.filter fun j => ‖x j - x i‖ ≤ L with hnear
    have hnearA : ∀ j ∈ near, j ∉ A := by
      intro j hj hjA
      exact absurd (Finset.mem_filter.mp hj).2 (not_le.mpr (hYi j hjA))
    set P : Finset Plane := near.image (fun j => x j - x i) with hP
    have hinj : ∀ j k : Fin N, x j - x i = x k - x i → j = k := fun j k e =>
      hx (sub_left_injective e)
    have h0P : (0 : Plane) ∈ P := by
      refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_self _⟩
      rw [sub_self, norm_zero]; exact hL0
    have hPint : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∃ n : ℕ, 1 ≤ n ∧
        |‖p - q‖ ^ 2 / aLJ ^ 2 - n| < τ0 := by
      intro p hp q hq hpq
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
      have hjk : j ≠ k := fun e => hpq (by rw [e])
      rw [sub_sub_sub_cancel_right]
      have hpos : 0 < ‖x j - x k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => hjk (hx e))
      set s := ‖x j - x k‖ ^ 2 / aLJ ^ 2 with hs
      have hs0 : 0 < s := by positivity
      have hsS : s ≤ S := by
        refine le_trans ?_ (le_max_right _ _)
        refine div_le_div_of_nonneg_right ?_ ha2.le
        have h1 : ‖x j - x k‖ ≤ 2 * L := by
          have := norm_sub_le_norm_sub_add_norm_sub (x j) (x i) (x k)
          rw [norm_sub_rev (x i)] at this
          linarith [(Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hk).2]
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        linarith [show (2 * L) ^ 2 = 4 * L ^ 2 by ring]
      have hphi : phi D x j < η := by
        have := fun h => hnearA j hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        exact not_le.mp this
      have h1 := term_le_phi D hx hjk.symm
      have e : uz D (x j - x k) = D.U s := uz_ne D (norm_pos_iff.mp hpos)
      rw [e] at h1
      obtain ⟨n, hn, h2⟩ := heta s hs0.le hsS (lt_of_le_of_lt h1
        (lt_of_lt_of_le hphi (min_le_left _ _)))
      exact ⟨n, hn, lt_of_lt_of_le h2 (min_le_left _ _)⟩
    have hPhex : ¬ IsHex δ (Subtype.val : P → Plane) ⟨0, h0P⟩ := by
      rintro ⟨Q, ν, hQ⟩
      refine hi.2 ?_
      have hpre : ∀ p : P, ∃ j ∈ near, x j - x i = p.1 := fun p => Finset.mem_image.mp p.2
      choose pre hpre1 hpre2 using hpre
      refine ⟨Q, fun d => pre (ν d), ⟨fun d hd => ?_, fun j hj hd => ?_⟩⟩
      · obtain ⟨h1, h2⟩ := hQ.near d hd
        constructor
        · intro e
          refine h1 (Subtype.ext ?_)
          have := hpre2 (ν d)
          rw [e, sub_self] at this
          exact this.symm
        · change ‖x (pre (ν d)) - x i - Q (ev d)‖ ≤ δ * aLJ
          rw [hpre2]
          change ‖(ν d).1 - 0 - Q (ev d)‖ ≤ δ * aLJ at h2
          rwa [sub_zero] at h2
      · have hjn : j ∈ near := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd.trans ?_⟩
          linarith
        have hpP : x j - x i ∈ P := Finset.mem_image.mpr ⟨j, hjn, rfl⟩
        have hne : (⟨x j - x i, hpP⟩ : P) ≠ ⟨0, h0P⟩ := by
          intro e
          exact hj (hx (sub_eq_zero.mp (congrArg Subtype.val e)))
        have hd' : ‖(⟨x j - x i, hpP⟩ : P).1 - (⟨0, h0P⟩ : P).1‖ ≤ 13 / 10 * aLJ := by
          change ‖x j - x i - 0‖ ≤ _
          rwa [sub_zero]
        obtain ⟨d, hd1, hd2⟩ := hQ.cover ⟨x j - x i, hpP⟩ hne hd'
        refine ⟨d, hd1, hinj _ _ ?_⟩
        rw [hpre2, hd2]
    have hg := hgap P h0P hPint hPhex
    have hPsum : ∑ p ∈ P, uz D p = ∑ j ∈ near, uz D (x i - x j) := by
      rw [hP, Finset.sum_image (fun j _ k _ e => hinj j k e)]
      exact Finset.sum_congr rfl fun j _ => by rw [uz_sub_comm]
    have hsplit : ∑ j ∈ Finset.univ.erase i, uz D (x i - x j) =
        ∑ j ∈ near, uz D (x i - x j) +
          (∑ j ∈ (Finset.univ \ near).filter (fun j => j ∉ A), uz D (x i - x j)) +
          ∑ j ∈ A.filter (fun j => L < ‖x j - x i‖), uz D (x i - x j) := by
      have h0 : uz D (x i - x i) = 0 := by rw [sub_self, uz_zero]
      rw [Finset.sum_erase (f := fun j => uz D (x i - x j)) _ h0, ← Finset.sum_sdiff (Finset.subset_univ near),
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ \ near) (fun j => j ∉ A)]
      have e : (Finset.univ \ near).filter (fun j => ¬ j ∉ A) =
          A.filter (fun j => L < ‖x j - x i‖) := by
        ext j
        simp only [hnear, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          not_le, not_not]
        exact and_comm
      rw [e]
      ring
    have hfar : -(c / 4) ≤ ∑ j ∈ (Finset.univ \ near).filter (fun j => j ∉ A), uz D (x i - x j) := by
      set T := (Finset.univ \ near).filter (fun j => j ∉ A) with hT
      have hfarT : ∀ j ∈ T, L ≤ ‖x j - x i‖ := by
        intro j hj
        rw [hT, Finset.mem_filter, Finset.mem_sdiff, hnear, Finset.mem_filter] at hj
        have : ¬ ‖x j - x i‖ ≤ L := fun h => hj.1.2 ⟨Finset.mem_univ _, h⟩
        exact (not_le.mp this).le
      have h1 := htail T x (hsepset _ (fun j hj => (Finset.mem_filter.mp hj).2)) (x i) L hL0 hfarT
      have h2 : ∑ j ∈ T, |uz D (x i - x j)| ≤ CV * ∑ j ∈ T, ((1 + ‖x j - x i‖ ^ 2) ^ 3)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        rw [uz_sub_comm]
        exact hV _
      have h3 := mul_le_mul_of_nonneg_left h1 hCV.le
      have h4 := Finset.abs_sum_le_sum_abs (fun j => uz D (x i - x j)) T
      have h5 := (abs_le.mp (h4.trans (h2.trans (h3.trans hLtail)))).1
      exact h5
    have hAfar : -Bf i ≤ ∑ j ∈ A.filter (fun j => L < ‖x j - x i‖), uz D (x i - x j) := by
      simp only [hBf]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ => neg_abs_le _
    have hphi : phi D x i < η := by
      have := fun h => hYA i hiY (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      exact not_le.mp this
    have hηc : η ≤ c / 4 := min_le_right _ _
    have hG := Gf_eq D x i
    rw [hsplit, ← hPsum] at hG
    by_contra h
    push Not at h
    linarith [h.1, h.2]
  have hTBcard : (TB.card : ℝ) ≤ 4 * CV * Kp / c * A.card := by
    have h1 : (TB.card : ℝ) * (c / 4) ≤ ∑ i ∈ TB, Bf i := by
      have := Finset.card_nsmul_le_sum TB Bf (c / 4) (fun i hi => (Finset.mem_filter.mp hi).2)
      rwa [nsmul_eq_mul] at this
    have h2 : ∑ i ∈ TB, Bf i ≤ ∑ i ∈ Y, Bf i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have h3 : ∑ i ∈ Y, Bf i =
        ∑ j ∈ A, ∑ i ∈ Y.filter (fun i => L < ‖x j - x i‖), |uz D (x i - x j)| := by
      simp only [hBf, Finset.sum_filter]
      exact Finset.sum_comm
    have h4 : ∀ j ∈ A, ∑ i ∈ Y.filter (fun i => L < ‖x j - x i‖), |uz D (x i - x j)| ≤ CV * Kp := by
      intro j _
      set T := Y.filter (fun i => L < ‖x j - x i‖) with hT
      have h5 : ∑ i ∈ T, |uz D (x i - x j)| ≤ CV * ∑ i ∈ T, ((1 + ‖x i - x j‖ ^ 2) ^ 3)⁻¹ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => hV _
      exact h5.trans (mul_le_mul_of_nonneg_left
        (hsum3 T x (hsepset _ (fun i hi => hYA i (Finset.mem_filter.mp hi).1)) (x j)) hCV.le)
    have h6 := Finset.sum_le_sum h4
    rw [Finset.sum_const, nsmul_eq_mul] at h6
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have hTGcard : (TG.card : ℝ) ≤ 32 * (Ch * Kp) / c ^ 2 * excess D x := by
    have h1 : (TG.card : ℝ) * (c / 4) ^ 2 ≤ ∑ i ∈ TG, Gf D x i ^ 2 := by
      have := Finset.card_nsmul_le_sum TG (fun i => Gf D x i ^ 2) ((c / 4) ^ 2)
        (fun i hi => pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hi).2 2)
      rwa [nsmul_eq_mul] at this
    have h2 : ∑ i ∈ TG, Gf D x i ^ 2 ≤ ∑ i ∈ Y, Gf D x i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => sq_nonneg _)
    have h3 : ∑ i ∈ Y, Gf D x i ^ 2 ≤ Ch * Kp * Psi D x := by
      refine large_sieve D x Y (by positivity) (fun i _ => ?_)
      have h4 : ∑ j ∈ Y, |hf D (x i - x j)| ≤ Ch * ∑ j ∈ Y, ((1 + ‖x j - x i‖ ^ 2) ^ 3)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_sub_rev]
        exact hh _
      exact h4.trans (mul_le_mul_of_nonneg_left (hsum3 Y x (hsepset _ hYA) (x i)) hCh.le)
    have h5 : Psi D x ≤ 2 * excess D x := by
      have h6 := excess_identity D x
      have := Finset.sum_nonneg (s := Finset.univ) fun i _ => phi_nonneg D hx i
      linarith
    have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ Ch * Kp by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have h1 := (Finset.card_le_card hcover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have h2 : ((Finset.univ.filter fun i => ¬ IsHex δ x i).card : ℝ) ≤
      (Finset.univ \ Y).card + TB.card + TG.card := by exact_mod_cast h1
  have h3 := mul_le_mul_of_nonneg_left hAcard
    (show 0 ≤ 1 + M + 4 * CV * Kp / c by positivity)
  have h4 : (1 + M + 4 * CV * Kp / c) * (2 / η * excess D x) +
      32 * (Ch * Kp) / c ^ 2 * excess D x =
      (2 / η * (1 + M + 4 * CV * Kp / c) + 32 * (Ch * Kp) / c ^ 2) * excess D x := by ring
  have h5 : (1 + M) * (A.card : ℝ) + 4 * CV * Kp / c * A.card =
      (1 + M + 4 * CV * Kp / c) * A.card := by ring
  linarith

end Soft

end LJ.Local
