import LJLocal.Excess

/-!
# Propagation of the hexagonal structure, and local order
-/

namespace LJ.Local

open LJ
open OAI.SharpPlanar (hexNat firstShell firstShell_iff)

/-- Developing the lattice from a hexagonal point. -/
lemma propagate {ι : Type*} {δ : ℝ} (hδ : δ ≤ 1 / 20) (x : ι → Plane) (i : ι)
    (Q0 : Plane ≃ₗᵢ[ℝ] Plane) (ν0 : ℤ × ℤ → ι) (h0 : HexData δ x i Q0 ν0) (n : ℕ)
    (hball : ∀ j, ‖x j - x i‖ ≤ n * (21 / 20 * aLJ) → IsHex δ x j) :
    ∀ m : ℕ, m ≤ n → ∀ p : ℤ × ℤ, p.1.natAbs + p.2.natAbs ≤ m →
      ∃ (j : ι) (Q : Plane ≃ₗᵢ[ℝ] Plane) (ν : ℤ × ℤ → ι), HexData δ x j Q ν ∧
        ‖x j - x i - Q0 (ev p)‖ ≤ 5 * δ * aLJ * m ^ 2 ∧
        (∀ c ∈ firstShell, ‖Q (ev c) - Q0 (ev c)‖ ≤ 5 * δ * aLJ * m) ∧
        ‖x j - x i‖ ≤ m * (21 / 20 * aLJ) := by
  have ha := aLJ_pos
  have hδ0 := h0.delta_nonneg
  intro m
  induction m with
  | zero =>
    intro _ p hp
    have hp0 : p = 0 := by
      refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> omega
    refine ⟨i, Q0, ν0, h0, ?_, ?_, ?_⟩
    · have : ev (0 : ℤ × ℤ) = 0 := by ext k; fin_cases k <;> simp [ev, triPoint]
      rw [hp0, this, map_zero, sub_zero, sub_self, norm_zero]
      simp
    · intro c _
      rw [sub_self, norm_zero]
      simp
    · simp
  | succ m ih =>
    intro hmn p hp
    have hda : 0 ≤ δ * aLJ := mul_nonneg hδ0 ha.le
    by_cases hle : p.1.natAbs + p.2.natAbs ≤ m
    · obtain ⟨j, Q, ν, h, e1, e2, e3⟩ := ih (by omega) p hle
      have hm : (m : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.le_succ m
      refine ⟨j, Q, ν, h, e1.trans ?_, fun c hc => (e2 c hc).trans ?_, e3.trans ?_⟩
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2)
          (by positivity)
      · exact mul_le_mul_of_nonneg_left hm (by positivity)
      · exact mul_le_mul_of_nonneg_right hm (by positivity)
    obtain ⟨u, hu, hpu⟩ : ∃ u ∈ firstShell, (p - u).1.natAbs + (p - u).2.natAbs ≤ m := by
      by_cases h1 : p.1 = 0
      · rcases lt_or_gt_of_ne (show p.2 ≠ 0 by omega) with h2 | h2
        · exact ⟨(0, -1), by decide, by simp only [Prod.fst_sub, Prod.snd_sub]; omega⟩
        · exact ⟨(0, 1), by decide, by simp only [Prod.fst_sub, Prod.snd_sub]; omega⟩
      · rcases lt_or_gt_of_ne h1 with h2 | h2
        · exact ⟨(-1, 0), by decide, by simp only [Prod.fst_sub, Prod.snd_sub]; omega⟩
        · exact ⟨(1, 0), by decide, by simp only [Prod.fst_sub, Prod.snd_sub]; omega⟩
    obtain ⟨j, Q, ν, h, e1, e2, e3⟩ := ih (by omega) (p - u) hpu
    have hstep : ‖x (ν u) - x j‖ ≤ 21 / 20 * aLJ :=
      (h.norm_nbr hu).2.trans (mul_le_mul_of_nonneg_right (by linarith) ha.le)
    have hfar : ‖x (ν u) - x i‖ ≤ (m + 1 : ℕ) * (21 / 20 * aLJ) := by
      have := norm_sub_le_norm_sub_add_norm_sub (x (ν u)) (x j) (x i)
      push_cast
      linarith
    have hn : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hmn
    obtain ⟨Q1, ν1, h1⟩ := hball (ν u)
      (hfar.trans (mul_le_mul_of_nonneg_right hn (by positivity)))
    obtain ⟨Q', ν', h', hQ'⟩ := h.align hδ hu h1
    refine ⟨ν u, Q', ν', h', ?_, fun c hc => ?_, hfar⟩
    · have e : x (ν u) - x i - Q0 (ev p) = (x j - x i - Q0 (ev (p - u))) +
          (x (ν u) - x j - Q (ev u)) + (Q (ev u) - Q0 (ev u)) := by
        rw [ev_sub, map_sub]; abel
      rw [e]
      refine (norm_add₃_le).trans ?_
      have f1 := (h.near u hu).2
      have f2 := e2 u hu
      push_cast
      have h4 : 0 ≤ δ * aLJ * m := mul_nonneg hda (Nat.cast_nonneg _)
      nlinarith
    · have := norm_sub_le_norm_sub_add_norm_sub (Q' (ev c)) (Q (ev c)) (Q0 (ev c))
      refine this.trans ?_
      have f1 := hQ' c hc
      have f2 := e2 c hc
      push_cast
      linarith

/-- A particle whose whole neighbourhood is hexagonal is regular. -/
lemma good_of_hex_ball (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    ∃ δ r : ℝ, 0 < δ ∧ δ ≤ 1 / 20 ∧ 0 ≤ r ∧ ∀ {ι : Type} (x : ι → Plane) (i : ι),
      (∀ j, ‖x j - x i‖ ≤ r → IsHex δ x j) → Good R ε x i := by
  classical
  have ha := aLJ_pos
  set n : ℕ := ⌈2 * (R + aLJ) / aLJ⌉₊ with hn
  set ε' := min ε (aLJ / 4) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by positivity)
  set δ : ℝ := min (1 / 20) (ε' / (5 * aLJ * ((n : ℝ) ^ 2 + 1))) with hδ
  have hden : 0 < 5 * aLJ * ((n : ℝ) ^ 2 + 1) := by positivity
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε'0 hden)
  have hδ1 : δ ≤ 1 / 20 := min_le_left _ _
  have herr : 5 * δ * aLJ * (n : ℝ) ^ 2 ≤ ε' := by
    have h1 : δ * (5 * aLJ * ((n : ℝ) ^ 2 + 1)) ≤ ε' :=
      (le_div_iff₀ hden).mp (min_le_right _ _)
    nlinarith [mul_nonneg hδ0.le ha.le]
  refine ⟨δ, n * (21 / 20 * aLJ), hδ0, hδ1, by positivity, fun {ι} x i hball => ?_⟩
  obtain ⟨Q0, ν0, h0⟩ := hball i (by rw [sub_self, norm_zero]; positivity)
  have key := propagate hδ1 x i Q0 ν0 h0 n hball n le_rfl
  have hlen : ∀ p : ℤ × ℤ, ‖ev p‖ ≤ R + aLJ → p.1.natAbs + p.2.natAbs ≤ n := by
    intro p hp
    have h1 := norm_ev_sq p
    set s : ℝ := |(p.1 : ℝ)| + |(p.2 : ℝ)| with hs
    have h2 : (aLJ * (s / 2)) ^ 2 ≤ ‖ev p‖ ^ 2 := by
      rw [h1, mul_pow, hexNat_cast]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have e1 := sq_abs (p.1 : ℝ)
      have e2 := sq_abs (p.2 : ℝ)
      have e3 : -(|(p.1 : ℝ)| * |(p.2 : ℝ)|) ≤ (p.1 : ℝ) * p.2 := by
        rw [← abs_mul]; exact neg_abs_le _
      rw [hs]
      nlinarith [sq_nonneg (|(p.1 : ℝ)| - |(p.2 : ℝ)|)]
    have h3 := (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp h2
    have h4 : s ≤ 2 * (R + aLJ) / aLJ := by
      rw [le_div_iff₀ ha]; nlinarith
    have h5 : s ≤ n := h4.trans (Nat.le_ceil _)
    have e : ((p.1.natAbs + p.2.natAbs : ℕ) : ℝ) = s := by
      rw [hs, Nat.cast_add, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
    rw [← e] at h5
    exact_mod_cast h5
  set π : ℤ × ℤ → ι := fun p =>
    if h : p.1.natAbs + p.2.natAbs ≤ n then (key p h).choose else i with hπ
  have hπspec : ∀ p : ℤ × ℤ, ‖ev p‖ ≤ R + aLJ → IsHex δ x (π p) ∧
      ‖x (π p) - x i - Q0 (ev p)‖ ≤ ε' := by
    intro p hp
    have hl := hlen p hp
    simp only [hπ]
    rw [dif_pos hl]
    obtain ⟨Q, ν, h, e1, _, _⟩ := (key p hl).choose_spec
    exact ⟨⟨Q, ν, h⟩, e1.trans herr⟩
  refine ⟨Q0, π, fun p hp => (hπspec p hp).2, fun j hj => ?_⟩
  obtain ⟨p, hp⟩ := exists_near_lattice (Q0.symm (x j - x i))
  have h1 : ‖x j - x i - Q0 (ev p)‖ ≤ 2 / 3 * aLJ := by
    have : x j - x i - Q0 (ev p) = Q0 (Q0.symm (x j - x i) - ev p) := by
      rw [map_sub, Q0.apply_symm_apply]
    rw [this, Q0.norm_map]
    exact hp
  have h2 : ‖ev p‖ ≤ R + aLJ := by
    have := norm_le_norm_add_norm_sub' (ev p) (Q0.symm (x j - x i))
    rw [Q0.symm.norm_map, norm_sub_rev (ev p)] at this
    linarith
  refine ⟨p, h2, ?_⟩
  obtain ⟨⟨Q, ν, h⟩, e⟩ := hπspec p h2
  by_contra hne
  have h3 := h.dist_lower hδ1 (Ne.symm hne)
  have h4 : ‖x j - x (π p)‖ ≤ 2 / 3 * aLJ + aLJ / 4 := by
    have e1 : x j - x (π p) =
        (x j - x i - Q0 (ev p)) - (x (π p) - x i - Q0 (ev p)) := by abel
    rw [e1]
    exact (norm_sub_le _ _).trans (add_le_add h1 (e.trans (min_le_right _ _)))
  have h5 := mul_le_mul_of_nonneg_right hδ1 ha.le
  linarith

/-- The number of defective particles is linear in the excess. -/
theorem localOrder_of_aux (D : AuxData) : LocalOrder := by
  classical
  intro R ε hR hε
  have ha := aLJ_pos
  obtain ⟨δ, r, hδ, hδ1, hr, hgood⟩ := good_of_hex_ball R ε hR hε
  obtain ⟨K1, hK1, hnon⟩ := nonhex_le D hδ hδ1
  obtain ⟨Kp, hKp, _, _, hcount⟩ := packing_all (show 0 < aLJ / 2 by positivity)
  set M : ℝ := Kp * (1 + r ^ 2) ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨(1 + M) * K1, by positivity, fun N x hx => ?_⟩
  set I := Finset.univ.filter fun i => ¬ IsHex δ x i with hI
  set F : Fin N → Finset (Fin N) := fun j =>
    Finset.univ.filter fun i => IsHex δ x i ∧ ‖x i - x j‖ ≤ r with hF
  have hsub : (Finset.univ.filter fun i => ¬ Good R ε x i) ⊆ I ∪ I.biUnion F := by
    intro i hi
    have hbad := (Finset.mem_filter.mp hi).2
    by_cases hiI : i ∈ I
    · exact Finset.mem_union_left _ hiI
    have hihex : IsHex δ x i := by
      by_contra h
      exact hiI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have : ¬ ∀ j, ‖x j - x i‖ ≤ r → IsHex δ x j := fun h => hbad (hgood x i h)
    push Not at this
    obtain ⟨j, hj, hjn⟩ := this
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjn⟩, ?_⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hihex, ?_⟩
    rwa [norm_sub_rev]
  have hFc : ∀ j ∈ I, ((F j).card : ℝ) ≤ M := by
    intro j _
    refine hcount (F j) x (fun k hk l _ hkl => ?_) (x j) r hr
      (fun k hk => (Finset.mem_filter.mp hk).2.2)
    obtain ⟨Q, ν, h⟩ := (Finset.mem_filter.mp hk).2.1
    have h1 := h.dist_lower hδ1 hkl.symm
    rw [norm_sub_rev] at h1
    have h2 := mul_le_mul_of_nonneg_right hδ1 ha.le
    linarith
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := h1.trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  have h3 : ((Finset.univ.filter fun i => ¬ Good R ε x i).card : ℝ) ≤
      I.card + ∑ j ∈ I, ((F j).card : ℝ) := by exact_mod_cast h2
  have h4 := Finset.sum_le_sum hFc
  rw [Finset.sum_const, nsmul_eq_mul] at h4
  have h5 := mul_le_mul_of_nonneg_left (hnon N x hx) (show 0 ≤ 1 + M by positivity)
  have e : (nBad R ε x : ℝ) = (Finset.univ.filter fun i => ¬ Good R ε x i).card := by
    unfold nBad
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [e]
  have h6 : (1 + M) * (K1 * excess x) = (1 + M) * K1 * excess x := by ring
  linarith

/-- Away from the shell radii a regular particle sees exactly the lattice. -/
theorem matchedOfGood : MatchedOfGood := by
  intro R ε hε0 hε hfree ι x i hgood
  obtain ⟨Q, π, h1, h2⟩ := hgood
  have ha := aLJ_pos
  rw [min_eq_left hε] at h1
  have hR : ∀ p : ℤ × ℤ, ‖ev p‖ ≤ R → ‖ev p‖ ≤ R + aLJ := fun p hp => by linarith
  have hlt : ∀ p : ℤ × ℤ, ‖ev p‖ ≤ R + ε → ‖ev p‖ < R - ε := by
    intro p hp
    by_contra h
    exact hfree p ⟨not_lt.mp h, hp⟩
  have hmap : ∀ p : {p : ℤ × ℤ // ‖triPoint aLJ p‖ ≤ R}, ‖x (π p.1) - x i‖ ≤ R := by
    intro p
    have h3 := h1 p.1 (hR _ p.2)
    have h4 := norm_le_norm_add_norm_sub' (x (π p.1) - x i) (Q (ev p.1))
    rw [Q.norm_map] at h4
    have h5 := hlt p.1 (le_trans p.2 (by linarith))
    change ‖x (π p.1) - x i - Q (ev p.1)‖ ≤ ε at h3
    linarith
  set f : {p : ℤ × ℤ // ‖triPoint aLJ p‖ ≤ R} → {j : ι // ‖x j - x i‖ ≤ R} :=
    fun p => ⟨π p.1, hmap p⟩ with hf
  have hinj : Function.Injective f := by
    intro p q e
    have e' : π p.1 = π q.1 := congrArg Subtype.val e
    refine Subtype.ext ?_
    by_contra hne
    have h3 := h1 p.1 (hR _ p.2)
    have h4 := h1 q.1 (hR _ q.2)
    rw [← e'] at h4
    have h5 : ‖Q (ev p.1) - Q (ev q.1)‖ ≤ ε + ε := by
      have := norm_sub_le_norm_sub_add_norm_sub (Q (ev p.1)) (x (π p.1) - x i) (Q (ev q.1))
      rw [norm_sub_rev (Q (ev p.1)) (x (π p.1) - x i)] at this
      exact this.trans (add_le_add h3 h4)
    rw [← map_sub, Q.norm_map, ← ev_sub] at h5
    have h6 := (aLJ_le_norm_ev (sub_ne_zero.mpr hne)).trans h5
    linarith
  have hsurj : Function.Surjective f := by
    rintro ⟨j, hj⟩
    obtain ⟨p, hp, e⟩ := h2 j hj
    have h3 := h1 p hp
    rw [e] at h3
    have h4 := norm_le_norm_add_norm_sub' (Q (ev p)) (x j - x i)
    rw [Q.norm_map, norm_sub_rev (Q (ev p))] at h4
    change ‖x j - x i - Q (ev p)‖ ≤ ε at h3
    have h5 := hlt p (by linarith)
    exact ⟨⟨p, show ‖ev p‖ ≤ R by linarith⟩, Subtype.ext e⟩
  refine ⟨Q, Equiv.ofBijective f ⟨hinj, hsurj⟩, fun p => ?_⟩
  exact h1 p.1 (hR _ p.2)

end LJ.Local
