import LJLow.Window

/-!
# Averaging over the windows: the pointwise inequality

Let `Q = box M` and let `E` be a finite connected set.  `wins E M` is the set of all `x` such that
`E + x` meets `Q`, and `winsIn E M` the set of those with `E + x ⊆ Q`.  For `C ∈ 𝒮(Q)` the logarithm
of the weight of `C`, multiplied by `|E|`, is compared with the sum of the logarithms of the weights
of the sets `C_x` (`pointwise`).  This contains (ii), (iii) and (iv) of Section 14.4.
-/

namespace LJ.Low

open Finset
open SimpleGraph (Reachable Adj)

/-! ### Boxes and windows -/

/-- `Q_M = {1, …, M}²`. -/
def box (M : ℕ) : Finset Site := Icc (1 : ℤ) M ×ˢ Icc (1 : ℤ) M

lemma mem_box {M : ℕ} {x : Site} : x ∈ box M ↔ (1 ≤ x.1 ∧ x.1 ≤ M) ∧ 1 ≤ x.2 ∧ x.2 ≤ M := by
  rw [box, mem_product, mem_Icc, mem_Icc]

lemma card_box (M : ℕ) : (box M).card = M ^ 2 := by
  rw [box, card_product, Int.card_Icc]; simp [sq]

lemma box_pconn (M : ℕ) : PConn (box M : Set Site) := by
  rintro ⟨a, b⟩ hx ⟨c, d⟩ hy
  have hx' := mem_box.mp (mem_coe.mp hx)
  have hy' := mem_box.mp (mem_coe.mp hy)
  simp only at hx' hy'
  refine (reach_row' (a' := c) fun t h1 h2 => ?_).trans (reach_col' fun t h1 h2 => ?_)
  · refine mem_coe.mpr (mem_box.mpr ⟨⟨?_, ?_⟩, hx'.2⟩)
    · show 1 ≤ t; omega
    · show t ≤ M; omega
  · refine mem_coe.mpr (mem_box.mpr ⟨hy'.1, ?_, ?_⟩)
    · show 1 ≤ t; omega
    · show t ≤ M; omega

lemma box_min {M : ℕ} (hM : 1 ≤ M) : ((1, 1) : Site) ∈ box M ∧ ∀ z ∈ box M, ¬ SLt z (1, 1) := by
  constructor
  · rw [mem_box]; simp; exact_mod_cast hM
  · intro z hz h
    rw [mem_box] at hz
    unfold SLt at h
    simp only at h
    omega

/-- The windows which meet the box. -/
def wins (E : Finset Site) (M : ℕ) : Finset Site := (box M ×ˢ E).image fun p => p.1 - p.2

open Classical in
/-- The windows in the box. -/
noncomputable def winsIn (E : Finset Site) (M : ℕ) : Finset Site :=
  (wins E M).filter fun x => tr x E ⊆ box M

open Classical in
/-- The windows which meet the box and its complement. -/
noncomputable def winsBd (E : Finset Site) (M : ℕ) : Finset Site :=
  (wins E M).filter fun x => ¬ tr x E ⊆ box M

lemma sum_wins (E : Finset Site) (M : ℕ) (f : Site → ℝ) :
    ∑ x ∈ wins E M, f x = ∑ x ∈ winsIn E M, f x + ∑ x ∈ winsBd E M, f x := by
  classical
  exact (sum_filter_add_sum_filter_not _ _ _).symm

lemma mem_wins_of {E : Finset Site} {M : ℕ} {x y : Site} (hy : y ∈ box M) (h : y ∈ tr x E) :
    x ∈ wins E M :=
  mem_image.mpr ⟨(y, y - x), mem_product.mpr ⟨hy, mem_tr.mp h⟩, by simp⟩

/-- Every site of the box belongs to exactly `|E|` windows. -/
lemma card_windows {E : Finset Site} {M : ℕ} {y : Site} (hy : y ∈ box M) :
    ((wins E M).filter fun x => y ∈ tr x E).card = E.card := by
  have h : (wins E M).filter (fun x => y ∈ tr x E) = E.image fun e => y - e := by
    ext x
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨_, h⟩
      exact ⟨y - x, mem_tr.mp h, by simp⟩
    · rintro ⟨e, he, rfl⟩
      have h1 : y ∈ tr (y - e) E := mem_tr.mpr (by simpa using he)
      exact ⟨mem_wins_of hy h1, h1⟩
  rw [h, card_image_of_injective _ fun a b h => sub_right_injective h]

lemma card_winsIn_le {E : Finset Site} (hne : E.Nonempty) (M : ℕ) : (winsIn E M).card ≤ M ^ 2 := by
  classical
  obtain ⟨e, he⟩ := hne
  rw [← card_box]
  refine card_le_card_of_injOn (fun x => e + x) ?_ fun a _ b _ h => add_left_cancel h
  intro x hx
  exact (mem_filter.mp hx).2 (add_mem_tr.mpr he)

/-- There are at most `c_E M` windows at the boundary. -/
lemma exists_wins_bound {E : Finset Site} (hne : E.Nonempty) : ∃ R : ℕ, ∀ M : ℕ, 2 * R ≤ M →
    (winsBd E M).card ≤ 8 * R * M ∧ M ^ 2 ≤ (winsIn E M).card + 4 * R * M := by
  classical
  obtain ⟨R', hR', hER⟩ := exists_box E.finite_toSet
  obtain ⟨R, rfl⟩ := Int.eq_ofNat_of_zero_le hR'
  refine ⟨R, fun M hM => ?_⟩
  set I : Finset Site := Icc (1 + R : ℤ) (M - R) ×ˢ Icc (1 + R : ℤ) (M - R) with hI
  set J : Finset Site := Icc (1 - R : ℤ) (M + R) ×ˢ Icc (1 - R : ℤ) (M + R) with hJ
  have hE : ∀ e ∈ E, (-(R : ℤ) ≤ e.1 ∧ e.1 ≤ R) ∧ -(R : ℤ) ≤ e.2 ∧ e.2 ≤ R := fun e he =>
    ⟨abs_le.mp (hER e he).1, abs_le.mp (hER e he).2⟩
  have h1 : I ⊆ winsIn E M := by
    intro x hx
    have hx' : (1 + R ≤ x.1 ∧ x.1 ≤ M - R) ∧ 1 + R ≤ x.2 ∧ x.2 ≤ M - R := by
      rwa [hI, mem_product, mem_Icc, mem_Icc] at hx
    have h2 : tr x E ⊆ box M := by
      intro y hy
      have h3 := hE _ (mem_tr.mp hy)
      rw [Prod.fst_sub, Prod.snd_sub] at h3
      rw [mem_box]
      omega
    obtain ⟨e, he⟩ := hne
    have h3 : e + x ∈ tr x E := add_mem_tr.mpr he
    exact mem_filter.mpr ⟨mem_wins_of (h2 h3) h3, h2⟩
  have h2 : wins E M ⊆ J := by
    intro x hx
    obtain ⟨⟨q, e⟩, hp, rfl⟩ := mem_image.mp hx
    have h3 := mem_box.mp (mem_product.mp hp).1
    have h4 := hE _ (mem_product.mp hp).2
    simp only at h3 h4
    rw [hJ, mem_product, mem_Icc, mem_Icc]
    simp only [Prod.fst_sub, Prod.snd_sub]
    omega
  have h3 : I.card = (M - 2 * R) ^ 2 := by
    rw [hI, card_product, Int.card_Icc, sq]
    congr 1 <;> omega
  have h4 : J.card = (M + 2 * R) ^ 2 := by
    rw [hJ, card_product, Int.card_Icc, sq]
    congr 1 <;> omega
  have h5 : (winsIn E M).card + (winsBd E M).card = (wins E M).card :=
    card_filter_add_card_filter_not _
  have h6 := card_le_card h1
  have h7 := card_le_card h2
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hM
  rw [h3, show 2 * R + K - 2 * R = K by omega] at h6
  rw [h4] at h7
  constructor
  · nlinarith
  · nlinarith

/-! ### Constants -/

lemma hst_le : hst ≤ 3 := by
  have h1 : hst ≤ ∫ _, Real.log 8 ∂μ₂ := by
    refine MeasureTheory.integral_mono integrable_log_sym (MeasureTheory.integrable_const _) ?_
    intro k
    show Real.log (sym k) ≤ Real.log 8
    rcases (sym_nonneg k).eq_or_lt with h | h
    · rw [← h, Real.log_zero]; exact Real.log_nonneg (by norm_num)
    · exact Real.log_le_log h (sym_le k)
  have h2 : ∫ _, Real.log 8 ∂μ₂ = Real.log 8 := by simp
  rw [h2] at h1
  have h3 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  linarith

lemma log_four_le : Real.log 4 ≤ 2 := by
  have h3 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  linarith

/-- The cost of a hole which touches the boundary of a window. -/
noncomputable def cH (H : Finset Site) : ℝ :=
  3 * (bd (H : Set Site) : ℝ) + H.card +
    (Real.log 4 * bd (H : Set Site) + (hst + Real.log 4) * H.card)

lemma cH_nonneg (H : Finset Site) : 0 ≤ cH H := by
  have h1 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 := hst_nonneg
  unfold cH
  positivity

lemma cH_le {H : Finset Site} (hH : H.Nonempty) : cH H ≤ Real.exp (2 * bd (H : Set Site)) := by
  set b : ℝ := (bd (H : Set Site) : ℝ) with hb
  have h1 : (16 : ℝ) * H.card ≤ b ^ 2 := by rw [hb]; exact_mod_cast card_le_bd H
  have h2 : (4 : ℝ) ≤ b := by rw [hb]; exact_mod_cast four_le_bd H.finite_toSet (coe_nonempty.mpr hH)
  have h3 := hst_le
  have h4 := log_four_le
  have h5 : cH H ≤ 5 * b + 6 * H.card := by
    unfold cH
    have : (0 : ℝ) ≤ H.card := Nat.cast_nonneg _
    nlinarith
  have h6 := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ b)
  have h7 : (5 : ℝ) ≤ Real.exp b := by linarith [Real.add_one_le_exp b]
  have h8 : Real.exp (2 * b) = Real.exp b * Real.exp b := by rw [← Real.exp_add]; ring_nf
  rw [h8]
  nlinarith

/-! ### The pointwise inequality -/

section pointwise

variable {β l : ℝ} {U : Finset Site → ℝ} {E C : Finset Site} {M : ℕ}

/-- The logarithm of the weight of a solid set in terms of its holes. -/
lemma log_wz_sol {E C : Finset Site} (h : IsSol E C) (hU : ∀ H ∈ scs (E \ C), U H ≠ 0) :
    Real.log (wz β l C * ∏ H ∈ scs (E \ C), U H) = l * E.card - β / 2 * bd (E : Set Site) +
      ∑ H ∈ scs (E \ C), (Real.log (U H) - β / 2 * bd (H : Set Site) - l * H.card) -
        Real.log (tau (gr (C : Set Site))) := by
  rw [Real.log_mul (wz_pos C).ne' (prod_ne_zero_iff.mpr hU), Real.log_prod hU, wz,
    Real.log_div (Real.exp_pos _).ne' (tau_gr_pos C).ne', Real.log_exp]
  have h1 : (E.card : ℝ) = C.card + ∑ H ∈ scs (E \ C), (H.card : ℝ) := by
    exact_mod_cast h.card_eq
  have h2 : (bd (C : Set Site) : ℝ) = bd (E : Set Site) + ∑ H ∈ scs (E \ C), (bd (H : Set Site) : ℝ) := by
    exact_mod_cast h.bd_eq
  rw [h1, h2, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  ring

open Classical in
/-- The holes which meet the window. -/
noncomputable def meets (E : Finset Site) (Y : Finset (Finset Site)) : Finset (Finset Site) :=
  Y.filter fun H => ¬ Disjoint H E

lemma mem_meets {E H : Finset Site} {Y : Finset (Finset Site)} :
    H ∈ meets E Y ↔ H ∈ Y ∧ ¬ Disjoint H E := by
  classical
  rw [meets, mem_filter]

/-- Part (iii): the terms of the holes. -/
lemma holes_average (hne : E.Nonempty) (h : IsSol (box M) C) (φ : Finset Site → ℝ)
    (hφ : ∀ H, φ H ≤ H.card) :
    E.card * ∑ H ∈ scs (box M \ C), φ H ≤
      ∑ x ∈ winsIn E M, ∑ H ∈ inH (tr x E) (scs (box M \ C)), φ H +
      (∑ x ∈ winsIn E M, ∑ H ∈ outH (tr x E) (scs (box M \ C)), (H.card : ℝ) +
        ∑ x ∈ winsBd E M, ∑ H ∈ meets (tr x E) (scs (box M \ C)), (H.card : ℝ)) := by
  classical
  set Y := scs (box M \ C) with hY
  have e1 : ∑ x ∈ winsIn E M, ∑ H ∈ inH (tr x E) Y, φ H =
      ∑ H ∈ Y, (((winsIn E M).filter fun x => H ∈ inH (tr x E) Y).card : ℝ) * φ H := by
    have : ∀ x, ∑ H ∈ inH (tr x E) Y, φ H = ∑ H ∈ Y, if H ∈ inH (tr x E) Y then φ H else 0 := by
      intro x
      rw [← sum_filter]
      congr 1
      ext H; rw [mem_filter]; exact ⟨fun h => ⟨(mem_inH.mp h).1, h⟩, fun h => h.2⟩
    simp_rw [this]
    rw [sum_comm]
    refine sum_congr rfl fun H _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have e2 : ∑ x ∈ winsIn E M, ∑ H ∈ outH (tr x E) Y, (H.card : ℝ) =
      ∑ H ∈ Y, (((winsIn E M).filter fun x => H ∈ outH (tr x E) Y).card : ℝ) * H.card := by
    have : ∀ x, ∑ H ∈ outH (tr x E) Y, (H.card : ℝ) =
        ∑ H ∈ Y, if H ∈ outH (tr x E) Y then (H.card : ℝ) else 0 := by
      intro x
      rw [← sum_filter]
      congr 1
      ext H; rw [mem_filter]; exact ⟨fun h => ⟨(mem_outH.mp h).1, h⟩, fun h => h.2⟩
    simp_rw [this]
    rw [sum_comm]
    refine sum_congr rfl fun H _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have e3 : ∑ x ∈ winsBd E M, ∑ H ∈ meets (tr x E) Y, (H.card : ℝ) =
      ∑ H ∈ Y, (((winsBd E M).filter fun x => H ∈ meets (tr x E) Y).card : ℝ) * H.card := by
    have : ∀ x, ∑ H ∈ meets (tr x E) Y, (H.card : ℝ) =
        ∑ H ∈ Y, if H ∈ meets (tr x E) Y then (H.card : ℝ) else 0 := by
      intro x
      rw [← sum_filter]
      congr 1
      ext H; rw [mem_filter]; exact ⟨fun h => ⟨(mem_meets.mp h).1, h⟩, fun h => h.2⟩
    simp_rw [this]
    rw [sum_comm]
    refine sum_congr rfl fun H _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [e1, e2, e3, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun H hH => ?_
  obtain ⟨y, hy⟩ := scs_nonempty hH
  have hyQ : y ∈ box M := (mem_sdiff.mp (scs_subset hH hy)).1
  have hcard := card_windows (E := E) hyQ
  set W := (wins E M).filter fun x => y ∈ tr x E with hW
  set n := ((winsIn E M).filter fun x => H ∈ inH (tr x E) Y).card with hn
  set m1 := ((winsIn E M).filter fun x => H ∈ outH (tr x E) Y).card with hm1
  set m2 := ((winsBd E M).filter fun x => H ∈ meets (tr x E) Y).card with hm2
  have h1 : n ≤ E.card := by
    rw [← hcard]
    refine card_le_card fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx1).1, (mem_inH.mp hx2).2.1 hy⟩
  have h2 : E.card ≤ n + m1 + m2 := by
    rw [← hcard]
    refine (card_le_card (t := ((winsIn E M).filter fun x => H ∈ inH (tr x E) Y) ∪
      ((winsIn E M).filter fun x => H ∈ outH (tr x E) Y) ∪
      ((winsBd E M).filter fun x => H ∈ meets (tr x E) Y)) fun x hx => ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
    rw [mem_union, mem_union]
    by_cases hin : tr x E ⊆ box M
    · left
      have hxin : x ∈ winsIn E M := mem_filter.mpr ⟨hx1, hin⟩
      by_cases hd : Disjoint H (rim (tr x E))
      · exact Or.inl (mem_filter.mpr ⟨hxin, mem_inH.mpr
          ⟨hH, subset_of_sconn (mem_scs.mp hH).2.2.1 hy hx2 hd, hd⟩⟩)
      · exact Or.inr (mem_filter.mpr ⟨hxin, mem_outH.mpr ⟨hH, hd⟩⟩)
    · right
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx1, hin⟩, mem_meets.mpr
        ⟨hH, fun hd => disjoint_left.mp hd hy hx2⟩⟩
  have h1' : (n : ℝ) ≤ E.card := by exact_mod_cast h1
  have h2' : (E.card : ℝ) ≤ n + m1 + m2 := by exact_mod_cast h2
  have h3 := hφ H
  have h4 : (0 : ℝ) ≤ H.card := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h1')]

/-- Part (iv), summed over the windows. -/
lemma trees_average (hM : 1 ≤ M) (hne : E.Nonempty) (hE : PConn (E : Set Site))
    (h : IsSol (box M) C) :
    ∑ x ∈ winsIn E M, Real.log (tau (gr ((tr x E \
        (inH (tr x E) (scs (box M \ C))).biUnion id : Finset Site) : Set Site))) ≤
      E.card * Real.log (tau (gr (C : Set Site))) + (M : ℝ) ^ 2 * Real.log 4 +
        (winsBd E M).card * E.card * (2 * Real.log ((M : ℝ) ^ 2)) +
        ∑ x ∈ winsIn E M, ∑ H ∈ outH (tr x E) (scs (box M \ C)),
          (Real.log 4 * bd (H : Set Site) + (hst + Real.log 4) * H.card) := by
  classical
  obtain ⟨hoQ, homin⟩ := box_min hM
  have hQne : (box M).Nonempty := ⟨_, hoQ⟩
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hCconn : PConn (C : Set Site) := h.pconn (box_pconn M)
  have hoC : ((1, 1) : Site) ∈ C := h.rim (min_mem_rim hoQ homin)
  have hCcard : (C.card : ℝ) ≤ (M : ℝ) ^ 2 := by
    have := card_le_card h.sub
    rw [card_box] at this
    exact_mod_cast this
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast card_pos.mpr ⟨_, hoC⟩
  have hM2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hM)
  have hΛ : 0 ≤ 2 * Real.log ((M : ℝ) ^ 2) := by
    have := Real.log_nonneg hM2; linarith
  set ℓ : Site → ℝ := fun y => Real.log (gA C y) with hℓ
  have hτ : Real.log (tau (gr (C : Set Site))) = ∑ y ∈ C, ℓ y := log_tau_eq ⟨_, hoC⟩ hCconn
  have hτ0 : 0 ≤ ∑ y ∈ C, ℓ y := by
    rw [← hτ]
    refine Real.log_nonneg ?_
    exact_mod_cast tau_pos (gr_edgeSet_finite C.finite_toSet)
  -- lower bound for `ℓ`
  have hℓlow : ∀ y ∈ C, -ℓ y ≤ 2 * Real.log ((M : ℝ) ^ 2) := by
    intro y hy
    rcases SLt_trichotomy (1, 1) y with h1 | h1 | h1
    · have h2 := le_gA_of_reachable hy h1 (hCconn y hy _ hoC)
      have h3 : 0 < 1 / (C.card : ℝ) ^ 2 := by positivity
      have h4 := Real.log_le_log h3 h2
      rw [one_div, Real.log_inv, Real.log_pow] at h4
      have h5 := Real.log_le_log hCpos hCcard
      push_cast at h4
      simp only [hℓ]
      linarith
    · have h2 : ℓ y = 0 := by
        simp only [hℓ]
        rw [gA_min fun z hz => h1 ▸ homin z (h.sub hz), Real.log_zero]
      rw [h2, neg_zero]; exact hΛ
    · exact absurd h1 (homin y (h.sub hy))
  -- the smallest site of `E`
  obtain ⟨e, heE, hemin⟩ : ∃ e ∈ E, ∀ z ∈ E, ¬ SLt z e := by
    obtain ⟨e, he, hmin, _⟩ := tau_eq_prod hne hE
    refine ⟨e, he, fun z hz hze => ?_⟩
    by_cases hz' : z = e
    · exact hze.ne hz'
    · exact (hmin z hz hz').asymm hze
  have hshift : ∀ x, ∀ z ∈ tr x E, ¬ SLt z (e + x) := by
    intro x z hz hlt
    refine hemin _ (mem_tr.mp hz) ?_
    unfold SLt at *
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *
    omega
  have h1 : ∑ x ∈ winsIn E M, Real.log (tau (gr ((tr x E \
        (inH (tr x E) (scs (box M \ C))).biUnion id : Finset Site) : Set Site))) ≤
      ∑ x ∈ winsIn E M, ∑ y ∈ (C ∩ tr x E).erase (e + x), ℓ y +
        ∑ x ∈ winsIn E M, ∑ H ∈ outH (tr x E) (scs (box M \ C)),
          (Real.log 4 * bd (H : Set Site) + (hst + Real.log 4) * H.card) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    exact tau_window h (box_pconn M) hoQ homin (mem_filter.mp hx).2 (hE.tr x) (add_mem_tr.mpr heE)
      (hshift x)
  -- all windows
  have h2 : ∑ x ∈ wins E M, ∑ y ∈ C ∩ tr x E, ℓ y = E.card * ∑ y ∈ C, ℓ y := by
    have : ∀ x, ∑ y ∈ C ∩ tr x E, ℓ y = ∑ y ∈ C, if y ∈ tr x E then ℓ y else 0 := by
      intro x; rw [← sum_filter, filter_mem_eq_inter]
    simp_rw [this]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, card_windows (h.sub hy)]
  -- the windows at the boundary
  have h3 : -∑ x ∈ winsBd E M, ∑ y ∈ C ∩ tr x E, ℓ y ≤
      (winsBd E M).card * E.card * (2 * Real.log ((M : ℝ) ^ 2)) := by
    rw [← sum_neg_distrib]
    calc _ ≤ ∑ x ∈ winsBd E M, (E.card : ℝ) * (2 * Real.log ((M : ℝ) ^ 2)) := by
          refine sum_le_sum fun x _ => ?_
          rw [← sum_neg_distrib]
          calc _ ≤ ∑ y ∈ C ∩ tr x E, 2 * Real.log ((M : ℝ) ^ 2) :=
                sum_le_sum fun y hy => hℓlow y (mem_inter.mp hy).1
            _ = ((C ∩ tr x E).card : ℝ) * (2 * Real.log ((M : ℝ) ^ 2)) := by
                rw [sum_const, nsmul_eq_mul]
            _ ≤ _ := by
                refine mul_le_mul_of_nonneg_right ?_ hΛ
                have := card_le_card (inter_subset_right (s₁ := C) (s₂ := tr x E))
                rw [card_tr] at this
                exact_mod_cast this
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  -- the smallest sites of the windows
  have h4 : -∑ x ∈ (winsIn E M).filter (fun x => e + x ∈ C), ℓ (e + x) ≤
      (M : ℝ) ^ 2 * Real.log 4 := by
    have hinj : Set.InjOn (fun x => e + x) ((winsIn E M).filter fun x => e + x ∈ C : Finset Site) :=
      fun a _ b _ h => add_left_cancel h
    rw [← sum_image (f := ℓ) hinj]
    set S := ((winsIn E M).filter fun x => e + x ∈ C).image fun x => e + x with hS
    have hSC : S ⊆ C := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
    have h5 := sum_sdiff (f := ℓ) hSC
    have h6 : ∑ y ∈ C \ S, ℓ y ≤ (M : ℝ) ^ 2 * Real.log 4 := by
      calc _ ≤ ∑ y ∈ C \ S, Real.log 4 := sum_le_sum fun y _ => log_gA_le C y
        _ = ((C \ S).card : ℝ) * Real.log 4 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ hCcard) hlog4
          exact_mod_cast card_le_card sdiff_subset
    linarith
  -- removal of the smallest sites
  have h5 : ∑ x ∈ winsIn E M, ∑ y ∈ (C ∩ tr x E).erase (e + x), ℓ y =
      ∑ x ∈ winsIn E M, ∑ y ∈ C ∩ tr x E, ℓ y -
        ∑ x ∈ (winsIn E M).filter (fun x => e + x ∈ C), ℓ (e + x) := by
    rw [sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with h6
    · rw [← add_sum_erase (C ∩ tr x E) ℓ (mem_inter.mpr ⟨h6, add_mem_tr.mpr heE⟩)]
      ring
    · rw [erase_eq_of_notMem fun h7 => h6 (mem_inter.mp h7).1, sub_zero]
  have h6 := sum_wins E M fun x => ∑ y ∈ C ∩ tr x E, ℓ y
  rw [h2] at h6
  rw [h5] at h1
  rw [hτ]
  linarith

/-- **The pointwise inequality.** -/
theorem pointwise (hβ : 0 ≤ β) (hM : 1 ≤ M) (hne : E.Nonempty) (hE : PConn (E : Set Site))
    (hU : ∀ H : Finset Site, U H ≤ Real.exp ((l + 1) * H.card + β / 2 * bd (H : Set Site)))
    (h : IsSol (box M) C) (hU0 : ∀ H ∈ scs (box M \ C), 0 < U H) :
    E.card * Real.log (wz β l C * ∏ H ∈ scs (box M \ C), U H) ≤
      ∑ x ∈ winsIn E M, (Real.log (wz β l (tr x E \ (inH (tr x E) (scs (box M \ C))).biUnion id) *
          ∏ H ∈ inH (tr x E) (scs (box M \ C)), U H) -
        3 * ∑ H ∈ outH (tr x E) (scs (box M \ C)), (bd (H : Set Site) : ℝ)) -
      ∑ x ∈ winsBd E M, 3 * ∑ H ∈ meets (tr x E) (scs (box M \ C)), (bd (H : Set Site) : ℝ) +
      (|l| * E.card * ((M : ℝ) ^ 2 - (winsIn E M).card) +
        (winsIn E M).card * (β / 2 * bd (E : Set Site)) + (M : ℝ) ^ 2 * Real.log 4 +
        (winsBd E M).card * E.card * (2 * Real.log ((M : ℝ) ^ 2))) +
      (∑ x ∈ winsIn E M, ∑ H ∈ outH (tr x E) (scs (box M \ C)), cH H +
        ∑ x ∈ winsBd E M, ∑ H ∈ meets (tr x E) (scs (box M \ C)), cH H) := by
  classical
  obtain ⟨hoQ, homin⟩ := box_min hM
  have hQne : (box M).Nonempty := ⟨_, hoQ⟩
  set Y := scs (box M \ C) with hY
  set φ : Finset Site → ℝ := fun H => if H ∈ Y then
    Real.log (U H) - β / 2 * bd (H : Set Site) - l * H.card else 0 with hφ
  have hφle : ∀ H, φ H ≤ H.card := by
    intro H
    simp only [hφ]
    split_ifs with hH
    · have := Real.log_le_log (hU0 H hH) (hU H)
      rw [Real.log_exp] at this
      linarith
    · exact Nat.cast_nonneg _
  have hφY : ∀ H ∈ Y, φ H = Real.log (U H) - β / 2 * bd (H : Set Site) - l * H.card :=
    fun H hH => ite_eq_left hH
  have h1 := holes_average hne h φ hφle
  have h2 := trees_average hM hne hE h
  rw [log_wz_sol h fun H hH => (hU0 H hH).ne', ← hY, ← sum_congr rfl hφY, card_box]
  have h3 : ∀ x ∈ winsIn E M, Real.log (wz β l (tr x E \ (inH (tr x E) Y).biUnion id) *
      ∏ H ∈ inH (tr x E) Y, U H) = l * E.card - β / 2 * bd (E : Set Site) +
        ∑ H ∈ inH (tr x E) Y, φ H -
        Real.log (tau (gr ((tr x E \ (inH (tr x E) Y).biUnion id : Finset Site) : Set Site))) := by
    intro x _
    obtain ⟨h4, h5⟩ := window_isSol (E := tr x E) h (box_pconn M) hQne
    have h6 := log_wz_sol (β := β) (l := l) (U := U) h4 (by
      rw [h5]; exact fun H hH => (hU0 H (mem_inH.mp hH).1).ne')
    rw [h5, card_tr, bd_tr] at h6
    rw [h6, sum_congr rfl fun H hH => hφY H (mem_inH.mp hH).1]
  rw [sum_sub_distrib, sum_congr rfl h3, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
  have h4 : ∀ (s : Finset Site) (f : Site → Finset (Finset Site)),
      ∑ x ∈ s, ∑ H ∈ f x, cH H = ∑ x ∈ s, 3 * ∑ H ∈ f x, (bd (H : Set Site) : ℝ) +
        ∑ x ∈ s, ∑ H ∈ f x, (H.card : ℝ) +
        ∑ x ∈ s, ∑ H ∈ f x, (Real.log 4 * bd (H : Set Site) + (hst + Real.log 4) * H.card) := by
    intro s f
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    rfl
  rw [h4, h4]
  have h5 : 0 ≤ ∑ x ∈ winsBd E M, ∑ H ∈ meets (tr x E) Y,
      (Real.log 4 * bd (H : Set Site) + (hst + Real.log 4) * H.card) := by
    have h6 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h7 := hst_nonneg
    exact sum_nonneg fun x _ => sum_nonneg fun H _ => by positivity
  have h6 : (0 : ℝ) ≤ E.card * (β / 2 * bd ((box M : Finset Site) : Set Site)) := by positivity
  have h7 : ((winsIn E M).card : ℝ) ≤ (M : ℝ) ^ 2 := by exact_mod_cast card_winsIn_le hne M
  have h8 : l * E.card * ((M : ℝ) ^ 2 - (winsIn E M).card) ≤
      |l| * E.card * ((M : ℝ) ^ 2 - (winsIn E M).card) := by
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr h7)
    exact mul_le_mul_of_nonneg_right (le_abs_self l) (Nat.cast_nonneg _)
  generalize ∑ x ∈ winsIn E M, ∑ H ∈ outH (tr x E) Y, (H.card : ℝ) = a1 at *
  generalize ∑ x ∈ winsBd E M, ∑ H ∈ meets (tr x E) Y, (H.card : ℝ) = a2 at *
  generalize ∑ x ∈ winsIn E M, ∑ H ∈ inH (tr x E) Y, φ H = a3 at *
  generalize ∑ H ∈ Y, φ H = a4 at *
  generalize ∑ x ∈ winsBd E M, ∑ H ∈ meets (tr x E) Y,
    (Real.log 4 * bd (H : Set Site) + (hst + Real.log 4) * H.card) = a5 at *
  generalize ∑ x ∈ winsIn E M, ∑ H ∈ outH (tr x E) Y,
    (Real.log 4 * bd (H : Set Site) + (hst + Real.log 4) * H.card) = a6 at *
  generalize ∑ x ∈ winsIn E M, 3 * ∑ H ∈ outH (tr x E) Y, (bd (H : Set Site) : ℝ) = a7 at *
  generalize ∑ x ∈ winsBd E M, 3 * ∑ H ∈ meets (tr x E) Y, (bd (H : Set Site) : ℝ) = a8 at *
  rw [Nat.cast_pow]
  linarith

end pointwise

end LJ.Low
