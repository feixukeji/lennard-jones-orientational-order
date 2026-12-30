import LJLocal.StatementPer
import LJLocal.Local

/-!
# Periodic configurations: deterministic facts, obtained from large finite blocks
-/

open Filter Topology

namespace LJ.Local

open LJ
open OAI.SharpPlanar (hexNat firstShell)

variable {N : ℕ} {b1 b2 : ℤ × ℤ}

/-! ### The period lattice -/

lemma perShift_add (b1 b2 s t : ℤ × ℤ) :
    perShift b1 b2 (s + t) = perShift b1 b2 s + perShift b1 b2 t := by
  unfold perShift
  rw [Prod.fst_add, Prod.snd_add, add_smul, add_smul]; abel

lemma perShift_zero (b1 b2 : ℤ × ℤ) : perShift b1 b2 0 = 0 := by simp [perShift]

lemma perShift_neg (b1 b2 s : ℤ × ℤ) : perShift b1 b2 (-s) = -perShift b1 b2 s := by
  unfold perShift
  rw [Prod.fst_neg, Prod.snd_neg, neg_smul, neg_smul]; abel

lemma perShift_sub (b1 b2 s t : ℤ × ℤ) :
    perShift b1 b2 (s - t) = perShift b1 b2 s - perShift b1 b2 t := by
  rw [sub_eq_add_neg, perShift_add, perShift_neg, ← sub_eq_add_neg]

/-- The translation vector. -/
noncomputable def lv (b1 b2 s : ℤ × ℤ) : Plane := ev (perShift b1 b2 s)

lemma lv_add (b1 b2 s t : ℤ × ℤ) : lv b1 b2 (s + t) = lv b1 b2 s + lv b1 b2 t := by
  unfold lv; rw [perShift_add, ev_add]

lemma lv_zero (b1 b2 : ℤ × ℤ) : lv b1 b2 0 = 0 := by
  unfold lv; rw [perShift_zero]; ext i; fin_cases i <;> simp [ev, triPoint]

lemma lv_neg (b1 b2 s : ℤ × ℤ) : lv b1 b2 (-s) = -lv b1 b2 s := by
  unfold lv; rw [perShift_neg, ev_neg]

lemma lv_sub (b1 b2 s t : ℤ × ℤ) : lv b1 b2 (s - t) = lv b1 b2 s - lv b1 b2 t := by
  unfold lv; rw [perShift_sub, ev_sub]

lemma lifted_eq (x : Fin N → Plane) (q : Fin N × (ℤ × ℤ)) :
    lifted b1 b2 x q = x q.1 + lv b1 b2 q.2 := rfl

lemma lifted_zero (x : Fin N → Plane) (i : Fin N) : lifted b1 b2 x (i, 0) = x i := by
  rw [lifted_eq, lv_zero, add_zero]

/-- The coordinates of `s` are bounded by those of the translation. -/
lemma shift_bound (hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0) : ∃ K : ℝ, 0 < K ∧ ∀ s : ℤ × ℤ,
    (s.1 : ℝ) ^ 2 + (s.2 : ℝ) ^ 2 ≤ K * ‖lv b1 b2 s‖ ^ 2 := by
  have ha := aLJ_pos
  set d : ℤ := b1.1 * b2.2 - b1.2 * b2.1 with hd
  set M : ℝ := (b1.1 : ℝ) ^ 2 + (b1.2 : ℝ) ^ 2 + (b2.1 : ℝ) ^ 2 + (b2.2 : ℝ) ^ 2 + 1 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨4 * M / aLJ ^ 2, by positivity, fun s => ?_⟩
  set n := perShift b1 b2 s with hn
  have n1 : (n.1 : ℝ) = s.1 * b1.1 + s.2 * b2.1 := by
    rw [hn]; simp [perShift]
  have n2 : (n.2 : ℝ) = s.1 * b1.2 + s.2 * b2.2 := by
    rw [hn]; simp [perShift]
  have dR : (d : ℝ) = b1.1 * b2.2 - b1.2 * b2.1 := by rw [hd]; push_cast; ring
  have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
    have : 0 < d ^ 2 := by positivity
    exact_mod_cast this
  have e1 : (d : ℝ) * s.1 = n.1 * b2.2 - n.2 * b2.1 := by rw [n1, n2, dR]; ring
  have e2 : (d : ℝ) * s.2 = b1.1 * n.2 - b1.2 * n.1 := by rw [n1, n2, dR]; ring
  have cs : ∀ p q u v : ℝ, (p * q - u * v) ^ 2 ≤ (p ^ 2 + u ^ 2) * (q ^ 2 + v ^ 2) := by
    intro p q u v
    nlinarith [sq_nonneg (p * v + u * q)]
  have h1 := cs n.1 b2.2 n.2 b2.1
  have h2 := cs b1.1 n.2 b1.2 n.1
  rw [← e1] at h1
  rw [← e2] at h2
  have hnn : (n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2 ≤ 2 * hexNat n := by
    linarith [hexNat_ge_half n]
  have hnorm : ‖lv b1 b2 s‖ ^ 2 = aLJ ^ 2 * hexNat n := by rw [lv, norm_ev_sq, hn]
  have h3 : (s.1 : ℝ) ^ 2 + (s.2 : ℝ) ^ 2 ≤ M * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) := by
    have h4 : (s.1 : ℝ) ^ 2 + (s.2 : ℝ) ^ 2 ≤ ((d : ℝ) * s.1) ^ 2 + ((d : ℝ) * s.2) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) hd1)
        (le_mul_of_one_le_left (sq_nonneg _) hd1)
    have h5 : ((d : ℝ) * s.1) ^ 2 + ((d : ℝ) * s.2) ^ 2 ≤
        ((b2.2 : ℝ) ^ 2 + (b2.1 : ℝ) ^ 2 + (b1.1 : ℝ) ^ 2 + (b1.2 : ℝ) ^ 2) *
          ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) := by
      refine (add_le_add h1 h2).trans (le_of_eq ?_)
      ring
    refine h4.trans (h5.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    rw [hM]; linarith
  rw [hnorm, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h6 := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left hnn hM0.le))
    (sq_nonneg aLJ)
  have h7 : 0 ≤ aLJ ^ 2 * (M * (hexNat n : ℝ)) := by positivity
  nlinarith

/-- Product form of the decay over the period lattice. -/
lemma lv_decay (hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0) : ∃ C : ℝ, 0 < C ∧ ∀ s : ℤ × ℤ,
    ((1 + ‖lv b1 b2 s‖ ^ 2) ^ 3)⁻¹ ≤
      C * ((1 + (s.1 : ℝ) ^ 2 + (s.2 : ℝ) ^ 2) ^ 3)⁻¹ := by
  obtain ⟨K, hK, h⟩ := shift_bound hdet
  refine ⟨(1 + K) ^ 3, by positivity, fun s => ?_⟩
  have h1 : 1 + (s.1 : ℝ) ^ 2 + (s.2 : ℝ) ^ 2 ≤ (1 + K) * (1 + ‖lv b1 b2 s‖ ^ 2) := by
    have := h s
    nlinarith [sq_nonneg ‖lv b1 b2 s‖]
  have h2 := pow_le_pow_left₀ (by positivity) h1 3
  rw [mul_pow] at h2
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact h2

lemma cube_le_gm (s : ℤ × ℤ) : ((1 + (s.1 : ℝ) ^ 2 + (s.2 : ℝ) ^ 2) ^ 3)⁻¹ ≤ gm s := by
  unfold gm
  rw [← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  have h1 : 1 + (s.1 : ℝ) ^ 2 ≤ 1 + (s.1 : ℝ) ^ 2 + (s.2 : ℝ) ^ 2 := by
    linarith [sq_nonneg (s.2 : ℝ)]
  have h2 : 1 + (s.2 : ℝ) ^ 2 ≤ 1 + (s.1 : ℝ) ^ 2 + (s.2 : ℝ) ^ 2 := by
    linarith [sq_nonneg (s.1 : ℝ)]
  have h3 : 1 ≤ 1 + (s.1 : ℝ) ^ 2 + (s.2 : ℝ) ^ 2 := by
    linarith [sq_nonneg (s.1 : ℝ), sq_nonneg (s.2 : ℝ)]
  refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans ?_
  rw [← sq]
  exact pow_le_pow_right₀ h3 (by norm_num)

/-- A shifted lattice still decays like the lattice. -/
lemma shifted_decay (v s : Plane) :
    ((1 + ‖v + s‖ ^ 2) ^ 3)⁻¹ ≤ (2 + 2 * ‖v‖ ^ 2) ^ 3 * ((1 + ‖s‖ ^ 2) ^ 3)⁻¹ := by
  have h1 : 1 + ‖s‖ ^ 2 ≤ (2 + 2 * ‖v‖ ^ 2) * (1 + ‖v + s‖ ^ 2) := by
    have h2 := norm_le_norm_add_norm_sub' s (v + s)
    rw [show s - (v + s) = -v by abel, norm_neg] at h2
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖v + s‖ - ‖v‖), sq_nonneg ‖v‖, sq_nonneg ‖v + s‖,
      mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖v + s‖)]
  have h4 := pow_le_pow_left₀ (by positivity) h1 3
  rw [mul_pow] at h4
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact h4

lemma abs_V_neg_part : ∀ r : ℝ, 0 ≤ r → -V r ≤ 16 * ((1 + r ^ 2) ^ 3)⁻¹ := by
  intro r hr
  rcases hr.lt_or_eq with hr0 | hr0
  swap
  · rw [← hr0]; norm_num [V]
  have e : V r = (r ^ 6)⁻¹ * ((r ^ 6)⁻¹ - 2) := by
    unfold V
    rw [show r ^ 12 = (r ^ 6) ^ 2 by ring]
    have : r ^ 6 ≠ 0 := by positivity
    field_simp
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  set u := (r ^ 6)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  rcases le_total r 1 with h | h
  · have h1 : -V r ≤ 1 := by
      rw [e]; nlinarith [sq_nonneg (u - 1)]
    have h2 : (1 + r ^ 2) ^ 3 ≤ 2 ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 3
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (1 + r ^ 2) ^ 3 by positivity)
    linarith
  · have h1 : -V r ≤ 2 * u := by
      rw [e]; nlinarith [sq_nonneg u]
    have h2 : (1 + r ^ 2) ^ 3 ≤ (2 * r ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 3
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : 2 * u * (2 * r ^ 2) ^ 3 = 16 := by
      rw [hu]; field_simp; ring
    linarith

/-! ### Summability -/

lemma summable_per (hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0) (x : Fin N → Plane) (z : Plane) :
    Summable fun q : Fin N × (ℤ × ℤ) => V ‖z - lifted b1 b2 x q‖ := by
  have ha := aLJ_pos
  obtain ⟨CV, hCV, hV⟩ := abs_V_le
  obtain ⟨C, hC, hdec⟩ := lv_decay hdet
  obtain ⟨K, hK, hsb⟩ := shift_bound hdet
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ j, ‖z - x j‖ := ⟨_, rfl⟩
  have hDj : ∀ j, ‖z - x j‖ ≤ D := fun j => hD ▸
    Finset.single_le_sum (f := fun j => ‖z - x j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have hD0 : 0 ≤ D := hD ▸ Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = D + aLJ := ⟨_, rfl⟩
  have hfin : {s : ℤ × ℤ | ‖lv b1 b2 s‖ < 2 * R}.Finite := by
    set B : ℤ := ⌈K * (2 * R) ^ 2⌉ with hB
    refine Set.Finite.subset ((Set.finite_Icc (-B) B).prod (Set.finite_Icc (-B) B))
      (fun s hs => ?_)
    have h1 := hsb s
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (le_of_lt (Set.mem_setOf_eq ▸ hs)) 2
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hK.le)
    have key : ∀ z : ℤ, (z : ℝ) ^ 2 ≤ K * (2 * R) ^ 2 → z ∈ Set.Icc (-B) B := by
      intro z hz
      have h4 : |(z : ℝ)| ≤ (z : ℝ) ^ 2 := by
        rcases eq_or_ne z 0 with h | h
        · simp [h]
        have h5 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs h
        rw [← sq_abs]; exact le_self_pow₀ h5 two_ne_zero
      have h6 := h4.trans (hz.trans (Int.le_ceil _))
      have h7 : |z| ≤ B := by exact_mod_cast h6
      exact abs_le.mp h7
    exact ⟨key _ (by linarith [sq_nonneg (s.2 : ℝ)]), key _ (by linarith [sq_nonneg (s.1 : ℝ)])⟩
  set g : Fin N × (ℤ × ℤ) → ℝ := fun q => CV * (2 + 2 * D ^ 2) ^ 3 * C * gm q.2 with hg
  have hgs : Summable g := by
    have h1 : Summable fun q : Fin N × (ℤ × ℤ) => gm q.2 := by
      refine (summable_prod_of_nonneg fun q => gm_nonneg q.2).mpr
        ⟨fun _ => summable_gm, Summable.of_finite⟩
    exact h1.mul_left _
  refine Summable.of_norm_bounded_eventually hgs ?_
  have hex : {q : Fin N × (ℤ × ℤ) | ‖lv b1 b2 q.2‖ < 2 * R}.Finite := by
    refine Set.Finite.subset (Set.finite_univ.prod hfin) (fun q hq => ?_)
    exact ⟨Set.mem_univ _, hq⟩
  refine (Filter.eventually_cofinite.mpr (hex.subset fun q hq => ?_))
  by_contra hfar
  apply hq
  have hfar' : 2 * R ≤ ‖lv b1 b2 q.2‖ := not_lt.mp hfar
  have e : z - lifted b1 b2 x q = (z - x q.1) - lv b1 b2 q.2 := by rw [lifted_eq]; abel
  have h1 : aLJ / 2 ≤ ‖z - lifted b1 b2 x q‖ := by
    have h2 := norm_sub_norm_le (lv b1 b2 q.2) (z - x q.1)
    rw [norm_sub_rev (lv b1 b2 q.2)] at h2
    rw [e]; linarith [hDj q.1]
  rw [Real.norm_eq_abs]
  refine (hV _ h1).trans ?_
  have h3 := shifted_decay (-(z - x q.1)) (lv b1 b2 q.2)
  have e2 : ‖-(z - x q.1) + lv b1 b2 q.2‖ = ‖z - lifted b1 b2 x q‖ := by
    rw [e, neg_add_eq_sub, norm_sub_rev]
  rw [e2, norm_neg] at h3
  have h4 : (2 + 2 * ‖z - x q.1‖ ^ 2) ^ 3 ≤ (2 + 2 * D ^ 2) ^ 3 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (hDj q.1) 2
    exact pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h7 : ((1 + ‖lv b1 b2 q.2‖ ^ 2) ^ 3)⁻¹ ≤ C * gm q.2 :=
    (hdec q.2).trans (mul_le_mul_of_nonneg_left (cube_le_gm q.2) hC.le)
  have h8 : 0 ≤ (2 + 2 * D ^ 2) ^ 3 := by positivity
  have h9 : 0 ≤ ((1 + ‖lv b1 b2 q.2‖ ^ 2) ^ 3)⁻¹ := by positivity
  have h5 := h3.trans (mul_le_mul h4 h7 h9 h8)
  have h6 := mul_le_mul_of_nonneg_left h5 hCV.le
  refine h6.trans (le_of_eq ?_)
  simp only [hg]; ring

/-! ### Translation invariance of hexagonality and qualification -/

/-- Translation of labels. -/
def tr (g : ℤ × ℤ) : Fin N × (ℤ × ℤ) ≃ Fin N × (ℤ × ℤ) :=
  (Equiv.refl _).prodCongr (Equiv.addRight g)

lemma tr_apply (g : ℤ × ℤ) (q : Fin N × (ℤ × ℤ)) : tr g q = (q.1, q.2 + g) := rfl

lemma lifted_tr (x : Fin N → Plane) (g : ℤ × ℤ) (q : Fin N × (ℤ × ℤ)) :
    lifted b1 b2 x (tr g q) = lifted b1 b2 x q + lv b1 b2 g := by
  rw [tr_apply, lifted_eq, lifted_eq, lv_add, add_assoc]

lemma HexData.translate {x : Fin N → Plane} {δ : ℝ} {i : Fin N × (ℤ × ℤ)}
    {Q : Plane ≃ₗᵢ[ℝ] Plane} {ν : ℤ × ℤ → Fin N × (ℤ × ℤ)}
    (h : HexData δ (lifted b1 b2 x) i Q ν) (g : ℤ × ℤ) :
    HexData δ (lifted b1 b2 x) (tr g i) Q (fun p => tr g (ν p)) := by
  refine ⟨fun p hp => ?_, fun j hj hd => ?_⟩
  · obtain ⟨h1, h2⟩ := h.near p hp
    refine ⟨fun e => h1 ((tr g).injective e), ?_⟩
    rw [lifted_tr, lifted_tr, add_sub_add_right_eq_sub]
    exact h2
  · have e : tr g ((tr g).symm j) = j := (tr g).apply_symm_apply j
    have h1 : (tr g).symm j ≠ i := fun c => hj (by rw [← e, c])
    have h2 : ‖lifted b1 b2 x ((tr g).symm j) - lifted b1 b2 x i‖ ≤ 13 / 10 * aLJ := by
      have h3 := hd
      rw [← e, lifted_tr, lifted_tr, add_sub_add_right_eq_sub] at h3
      exact h3
    obtain ⟨p, hp, hν⟩ := h.cover _ h1 h2
    exact ⟨p, hp, by rw [hν, e]⟩

lemma isHex_shift {x : Fin N → Plane} {δ : ℝ} {i : Fin N} {s : ℤ × ℤ}
    (h : IsHex δ (lifted b1 b2 x) (i, s)) : IsHex δ (lifted b1 b2 x) (i, 0) := by
  obtain ⟨Q, ν, h⟩ := h
  have h' := h.translate (-s)
  rw [tr_apply] at h'
  simp only [add_neg_cancel] at h'
  exact ⟨_, _, h'⟩

lemma good_shift {x : Fin N → Plane} {R ε : ℝ} {i : Fin N} {s : ℤ × ℤ}
    (h : Good R ε (lifted b1 b2 x) (i, s)) : Good R ε (lifted b1 b2 x) (i, 0) := by
  obtain ⟨Q, π, h1, h2⟩ := h
  have e0 : (i, (0 : ℤ × ℤ)) = tr (-s) (i, s) := by rw [tr_apply, add_neg_cancel]
  refine ⟨Q, fun p => tr (-s) (π p), fun p hp => ?_, fun j hj => ?_⟩
  · rw [e0, lifted_tr, lifted_tr, add_sub_add_right_eq_sub]
    exact h1 p hp
  · have e : tr (-s) ((tr (-s)).symm j) = j := (tr (-s)).apply_symm_apply j
    have h3 : ‖lifted b1 b2 x ((tr (-s)).symm j) - lifted b1 b2 x (i, s)‖ ≤ R := by
      have h4 := hj
      rw [← e, e0, lifted_tr, lifted_tr, add_sub_add_right_eq_sub] at h4
      exact h4
    obtain ⟨p, hp, hπ⟩ := h2 _ h3
    exact ⟨p, hp, show tr (-s) (π p) = j by rw [hπ, e]⟩

/-! ### Finite blocks -/

/-- The block of `m × m` periods. -/
def blockEmb (m : ℕ) (p : Fin N × (Fin m × Fin m)) : Fin N × (ℤ × ℤ) :=
  (p.1, ((p.2.1 : ℕ), (p.2.2 : ℕ)))

noncomputable def blockEquiv (N m : ℕ) : Fin (N * (m * m)) ≃ Fin N × (Fin m × Fin m) :=
  finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr finProdFinEquiv.symm)

noncomputable def blockConf (b1 b2 : ℤ × ℤ) (x : Fin N → Plane) (m : ℕ) :
    Fin (N * (m * m)) → Plane :=
  fun k => lifted b1 b2 x (blockEmb m (blockEquiv N m k))

lemma blockEmb_injective (m : ℕ) : Function.Injective (blockEmb (N := N) m) := by
  intro p q h
  unfold blockEmb at h
  simp only [Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext h.1 (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2))

lemma blockConf_injective {x : Fin N → Plane} (hx : Function.Injective (lifted b1 b2 x))
    (m : ℕ) : Function.Injective (blockConf b1 b2 x m) :=
  hx.comp ((blockEmb_injective m).comp (blockEquiv N m).injective)

/-- The translations of the block. -/
def blockS (m : ℕ) : Finset (ℤ × ℤ) := Finset.Ico (0 : ℤ) m ×ˢ Finset.Ico (0 : ℤ) m

lemma sum_block {M : Type*} [AddCommMonoid M] (m : ℕ) (f : Fin N × (ℤ × ℤ) → M) :
    ∑ p : Fin N × (Fin m × Fin m), f (blockEmb m p) = ∑ i, ∑ s ∈ blockS m, f (i, s) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_bij (fun (a : Fin m × Fin m) _ => (((a.1 : ℕ) : ℤ), ((a.2 : ℕ) : ℤ)))
    (fun a _ => ?_) (fun a _ b _ h => ?_) (fun s hs => ?_) (fun a _ => rfl)
  · have h1 := a.1.isLt
    have h2 := a.2.isLt
    rw [blockS, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
    omega
  · simp only [Prod.mk.injEq, Nat.cast_inj] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  · rw [blockS, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hs
    refine ⟨(⟨s.1.toNat, by omega⟩, ⟨s.2.toNat, by omega⟩), Finset.mem_univ _, ?_⟩
    refine Prod.ext ?_ ?_ <;> change ((Int.toNat _ : ℕ) : ℤ) = _ <;> omega

/-- The interaction between a block and its complement is `O(m)`. -/
lemma block_excess_le (hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0) (x : Fin N → Plane)
    (hx : Function.Injective (lifted b1 b2 x)) : ∃ K : ℝ, ∀ m : ℕ,
    excess (blockConf b1 b2 x m) ≤ (m : ℝ) ^ 2 * perExcess b1 b2 x + K * m := by
  classical
  obtain ⟨C, hC, hdec⟩ := lv_decay hdet
  set D : ℝ := ∑ i, ∑ j, ‖x i - x j‖ with hD
  have hDij : ∀ i j, ‖x i - x j‖ ≤ D := by
    intro i j
    have h1 := Finset.single_le_sum (f := fun j => ‖x i - x j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun i => ∑ j, ‖x i - x j‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    exact h1.trans h2
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  set A : ℝ := 16 * (2 + 2 * D ^ 2) ^ 3 * C with hA
  have hA0 : 0 ≤ A := by positivity
  set w : ℤ × ℤ → ℝ := fun d => ((1 + (d.1 : ℝ) ^ 2 + (d.2 : ℝ) ^ 2) ^ 3)⁻¹ with hw
  have hw0 : ∀ d, 0 ≤ w d := fun d => by positivity
  set w' : ℤ × ℤ → ℝ := fun d => w d * (|(d.1 : ℝ)| + |(d.2 : ℝ)|) with hw'
  have hw'le : ∀ d, w' d ≤ 2 * gm d := by
    intro d
    set X : ℝ := 1 + (d.1 : ℝ) ^ 2 + (d.2 : ℝ) ^ 2 with hX
    have hX1 : 1 ≤ X := by
      rw [hX]; linarith [sq_nonneg (d.1 : ℝ), sq_nonneg (d.2 : ℝ)]
    have hab : |(d.1 : ℝ)| + |(d.2 : ℝ)| ≤ 2 * X := by
      have h1 : |(d.1 : ℝ)| ≤ 1 + (d.1 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (|(d.1 : ℝ)| - 1), sq_abs (d.1 : ℝ), abs_nonneg (d.1 : ℝ)]
      have h2 : |(d.2 : ℝ)| ≤ 1 + (d.2 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (|(d.2 : ℝ)| - 1), sq_abs (d.2 : ℝ), abs_nonneg (d.2 : ℝ)]
      rw [hX]; linarith
    have h3 : (1 + (d.1 : ℝ) ^ 2) * (1 + (d.2 : ℝ) ^ 2) ≤ X ^ 2 := by
      have u1 : 1 + (d.1 : ℝ) ^ 2 ≤ X := by linarith [sq_nonneg (d.2 : ℝ)]
      have u2 : 1 + (d.2 : ℝ) ^ 2 ≤ X := by linarith [sq_nonneg (d.1 : ℝ)]
      have u3 : (0:ℝ) ≤ 1 + (d.2 : ℝ) ^ 2 := by positivity
      have u4 : (0:ℝ) ≤ X := by linarith
      rw [pow_two X]
      exact mul_le_mul u1 u2 u3 u4
    change (X ^ 3)⁻¹ * (|(d.1 : ℝ)| + |(d.2 : ℝ)|) ≤ 2 * gm d
    unfold gm
    rw [← mul_inv, ← div_eq_inv_mul, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 := mul_le_mul hab h3 (by positivity) (by positivity)
    have e : 2 * X * X ^ 2 = 2 * X ^ 3 := by ring
    linarith
  have hw's : Summable w' :=
    Summable.of_nonneg_of_le (fun d => mul_nonneg (hw0 d) (by positivity)) hw'le
      (summable_gm.mul_left 2)
  have hws : Summable w :=
    Summable.of_nonneg_of_le hw0 (fun d => cube_le_gm d) summable_gm
  refine ⟨A * (N : ℝ) ^ 2 * (∑' d, w' d) / 2, fun m => ?_⟩
  set y := blockConf b1 b2 x m with hy
  have hsum2 : 2 * energy y = ∑ i, ∑ s ∈ blockS m, ∑ j, ∑ t ∈ blockS m,
      V ‖lifted b1 b2 x (i, s) - lifted b1 b2 x (j, t)‖ := by
    rw [← sum_offdiag]
    have h1 : ∀ k : Fin (N * (m * m)), ∑ l ∈ Finset.univ.erase k, V ‖y k - y l‖ =
        ∑ l, V ‖y k - y l‖ := fun k => Finset.sum_erase _ (by simp [V])
    simp only [h1]
    rw [← sum_block m (fun p => ∑ j, ∑ t ∈ blockS m, V ‖lifted b1 b2 x p - lifted b1 b2 x (j, t)‖),
      ← Equiv.sum_comp (blockEquiv N m)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sum_block m (fun q => V ‖lifted b1 b2 x (blockEmb m (blockEquiv N m k)) -
      lifted b1 b2 x q‖), ← Equiv.sum_comp (blockEquiv N m)]
    rfl
  -- each particle of the block sees one full period sum minus the outside
  set P : Fin N → ℝ := fun i => ∑' q : Fin N × (ℤ × ℤ), V ‖x i - lifted b1 b2 x q‖ with hP
  have hrow : ∀ i s, s ∈ blockS m →
      ∑ j, ∑ t ∈ blockS m, V ‖lifted b1 b2 x (i, s) - lifted b1 b2 x (j, t)‖ ≤
        P i + ∑ j : Fin N, A * ∑' d : ℤ × ℤ, (if s - d ∈ blockS m then 0 else w d) := by
    intro i s _
    have hsumj : ∀ j : Fin N, Summable fun t : ℤ × ℤ =>
        V ‖lifted b1 b2 x (i, s) - lifted b1 b2 x (j, t)‖ := by
      intro j
      exact (summable_per hdet x (lifted b1 b2 x (i, s))).comp_injective
        (i := fun t : ℤ × ℤ => (j, t)) (fun a b e => (Prod.mk.inj e).2)
    have hPi : P i = ∑ j : Fin N, ∑' t : ℤ × ℤ,
        V ‖lifted b1 b2 x (i, s) - lifted b1 b2 x (j, t)‖ := by
      have h1 := summable_per hdet x (x i)
      rw [hP]
      change ∑' q : Fin N × (ℤ × ℤ), V ‖x i - lifted b1 b2 x q‖ = _
      rw [h1.tsum_prod' (fun j => h1.comp_injective (i := fun t : ℤ × ℤ => (j, t))
        (fun a b e => (Prod.mk.inj e).2)), tsum_fintype]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← (Equiv.subRight s).tsum_eq (fun t => V ‖x i - lifted b1 b2 x (j, t)‖)]
      refine tsum_congr fun t => ?_
      congr 2
      rw [Equiv.subRight_apply, lifted_eq, lifted_eq, lifted_eq, lv_sub]
      abel
    rw [hPi, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := (hsumj j).sum_add_tsum_subtype_compl (blockS m)
    have hout : -(∑' t : {t // t ∉ blockS m},
        V ‖lifted b1 b2 x (i, s) - lifted b1 b2 x (j, t.1)‖) ≤
        A * ∑' d : ℤ × ℤ, (if s - d ∈ blockS m then 0 else w d) := by
      have hsw : Summable fun t : ℤ × ℤ => (if t ∈ blockS m then 0 else A * w (s - t)) := by
        refine Summable.of_nonneg_of_le (fun t => ?_) (fun t => ?_)
          ((hws.comp_injective (i := fun t : ℤ × ℤ => s - t) sub_right_injective).mul_left A)
        · split
          · exact le_rfl
          · exact mul_nonneg hA0 (hw0 _)
        · split
          · exact mul_nonneg hA0 (hw0 _)
          · exact le_rfl
      have e1 : A * ∑' d : ℤ × ℤ, (if s - d ∈ blockS m then 0 else w d) =
          ∑' t : ℤ × ℤ, (if t ∈ blockS m then 0 else A * w (s - t)) := by
        rw [← tsum_mul_left, ← (Equiv.subLeft s).tsum_eq
          (fun d => A * (if s - d ∈ blockS m then 0 else w d))]
        refine tsum_congr fun t => ?_
        rw [Equiv.subLeft_apply, sub_sub_cancel, mul_ite, mul_zero]
      have e2 : ∑' t : {t // t ∉ blockS m},
          (-V ‖lifted b1 b2 x (i, s) - lifted b1 b2 x (j, t.1)‖) ≤
          ∑' t : {t // t ∉ blockS m}, A * w (s - t.1) := by
        refine Summable.tsum_le_tsum (fun t => ?_) ((hsumj j).neg.subtype _)
          (((hws.comp_injective (i := fun t : ℤ × ℤ => s - t) sub_right_injective).mul_left
            A).subtype _)
        refine (abs_V_neg_part _ (norm_nonneg _)).trans ?_
        have e : lifted b1 b2 x (i, s) - lifted b1 b2 x (j, t.1) =
            (x i - x j) + lv b1 b2 (s - t.1) := by
          rw [lifted_eq, lifted_eq, lv_sub]; abel
        rw [e]
        have h2 := shifted_decay (x i - x j) (lv b1 b2 (s - t.1))
        have h3 : (2 + 2 * ‖x i - x j‖ ^ 2) ^ 3 ≤ (2 + 2 * D ^ 2) ^ 3 := by
          have := pow_le_pow_left₀ (norm_nonneg _) (hDij i j) 2
          exact pow_le_pow_left₀ (by positivity) (by linarith) 3
        have h4 := h2.trans (mul_le_mul h3 (hdec (s - t.1)) (by positivity) (by positivity))
        have h5 := mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℝ) ≤ 16)
        refine h5.trans (le_of_eq ?_)
        rw [hA, hw]; ring
      rw [tsum_neg] at e2
      refine e2.trans (le_of_eq ?_)
      rw [e1]
      have e3 : ∑' t : {t // t ∉ blockS m}, A * w (s - t.1) =
          ∑' t : ℤ × ℤ, Set.indicator {t | t ∉ blockS m} (fun t => A * w (s - t)) t :=
        tsum_subtype {t | t ∉ blockS m} (fun t => A * w (s - t))
      rw [e3]
      refine tsum_congr fun t => ?_
      by_cases h : t ∈ blockS m
      · rw [if_pos h, Set.indicator_of_notMem (by simpa using h)]
      · rw [if_neg h, Set.indicator_of_mem (by simpa using h)]
    linarith
  have hcount : ∀ d : ℤ × ℤ,
      (((blockS m).filter fun s => s - d ∉ blockS m).card : ℝ) ≤
        (m : ℝ) * (|(d.1 : ℝ)| + |(d.2 : ℝ)|) := by
    intro d
    set I : Finset ℤ := Finset.Ico (0 : ℤ) m with hI
    have h1d : ∀ e : ℤ, (I.filter fun a => a - e ∉ I).card ≤ e.natAbs := by
      intro e
      rcases le_total 0 e with he | he
      · have : (I.filter fun a => a - e ∉ I) ⊆ Finset.Ico (0 : ℤ) e := by
          intro a ha
          rw [Finset.mem_filter, hI, Finset.mem_Ico, Finset.mem_Ico] at ha
          rw [Finset.mem_Ico]; omega
        refine (Finset.card_le_card this).trans ?_
        rw [Int.card_Ico]; omega
      · have : (I.filter fun a => a - e ∉ I) ⊆ Finset.Ico ((m : ℤ) + e) m := by
          intro a ha
          rw [Finset.mem_filter, hI, Finset.mem_Ico, Finset.mem_Ico] at ha
          rw [Finset.mem_Ico]; omega
        refine (Finset.card_le_card this).trans ?_
        rw [Int.card_Ico]; omega
    have hsub : ((blockS m).filter fun s => s - d ∉ blockS m) ⊆
        (I.filter fun a => a - d.1 ∉ I) ×ˢ I ∪ I ×ˢ (I.filter fun a => a - d.2 ∉ I) := by
      intro s hs
      rw [Finset.mem_filter] at hs
      have h1 : s.1 ∈ I ∧ s.2 ∈ I := Finset.mem_product.mp hs.1
      have h2 : ¬ (s.1 - d.1 ∈ I ∧ s.2 - d.2 ∈ I) := fun c =>
        hs.2 (Finset.mem_product.mpr c)
      rw [Finset.mem_union, Finset.mem_product, Finset.mem_product, Finset.mem_filter,
        Finset.mem_filter]
      tauto
    have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_product, Finset.card_product] at h3
    have hIc : I.card = m := by rw [hI, Int.card_Ico]; omega
    rw [hIc] at h3
    have h4 := h3.trans (Nat.add_le_add (Nat.mul_le_mul_right m (h1d d.1))
      (Nat.mul_le_mul_left m (h1d d.2)))
    have h5 : (((blockS m).filter fun s => s - d ∉ blockS m).card : ℝ) ≤
        (d.1.natAbs : ℝ) * m + (m : ℝ) * d.2.natAbs := by exact_mod_cast h4
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at h5
    linarith
  have hbdry : ∑ s ∈ blockS m, ∑' d : ℤ × ℤ, (if s - d ∈ blockS m then 0 else w d) ≤
      (m : ℝ) * ∑' d, w' d := by
    have hsi : ∀ s : ℤ × ℤ, Summable fun d : ℤ × ℤ => (if s - d ∈ blockS m then 0 else w d) := by
      intro s
      refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) hws
      · split
        · exact le_rfl
        · exact hw0 _
      · split
        · exact hw0 _
        · exact le_rfl
    rw [← Summable.tsum_finsetSum (fun s _ => hsi s), ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun d => ?_) (summable_sum fun s _ => hsi s)
      (hw's.mul_left _)
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right (hcount d) (hw0 d)
    refine this.trans (le_of_eq ?_)
    rw [hw']; ring
  have htot : 2 * energy y ≤ (m : ℝ) ^ 2 * ∑ i, P i +
      A * (N : ℝ) ^ 2 * ((m : ℝ) * ∑' d, w' d) := by
    rw [hsum2]
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum (s := blockS m) fun s hs => hrow i s hs
    refine h1.trans ?_
    have hcard : (blockS m).card = m * m := by
      rw [blockS, Finset.card_product, Int.card_Ico]
      simp
    have e : ∑ i : Fin N, ∑ s ∈ blockS m, (P i + ∑ _j : Fin N,
        A * ∑' d : ℤ × ℤ, (if s - d ∈ blockS m then 0 else w d)) =
        (m : ℝ) ^ 2 * ∑ i, P i + A * (N : ℝ) ^ 2 *
          ∑ s ∈ blockS m, ∑' d : ℤ × ℤ, (if s - d ∈ blockS m then 0 else w d) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hcard, ← Finset.mul_sum]
      push_cast
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hbdry (show 0 ≤ A * (N : ℝ) ^ 2 by positivity)
    linarith
  have hper : perExcess b1 b2 x = (1 / 2) * ∑ i, P i - N * eTri := rfl
  unfold excess
  rw [hper]
  push_cast
  linarith

/-! ### Deep particles -/

/-- The translations at distance at least `k` from the boundary of the block. -/
def deepS (m k : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (k : ℤ) ((m : ℤ) - k) ×ˢ Finset.Ico (k : ℤ) ((m : ℤ) - k)

lemma deepS_subset (m k : ℕ) : deepS m k ⊆ blockS m := by
  intro s hs
  rw [deepS, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hs
  rw [blockS, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
  omega

lemma deepS_card {m k : ℕ} (h : 2 * k ≤ m) : (deepS m k).card = (m - 2 * k) ^ 2 := by
  have e : ((m : ℤ) - k - k).toNat = m - 2 * k := by omega
  rw [deepS, Finset.card_product, Int.card_Ico, e, sq]

/-- Far enough from the boundary, the whole neighbourhood lies in the block. -/
lemma near_in_block (hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0) (x : Fin N → Plane) (r : ℝ) :
    ∃ k : ℕ, ∀ (m : ℕ) (i : Fin N) (s : ℤ × ℤ), s ∈ deepS m k → ∀ q : Fin N × (ℤ × ℤ),
      ‖lifted b1 b2 x q - lifted b1 b2 x (i, s)‖ ≤ r →
      ∃ l : Fin (N * (m * m)), blockEmb m (blockEquiv N m l) = q := by
  obtain ⟨K, hK, hsb⟩ := shift_bound hdet
  set D : ℝ := ∑ i, ∑ j, ‖x i - x j‖ with hD
  have hDij : ∀ i j, ‖x i - x j‖ ≤ D := by
    intro i j
    have h1 := Finset.single_le_sum (f := fun j => ‖x i - x j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun i => ∑ j, ‖x i - x j‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    exact h1.trans h2
  refine ⟨⌈K * (r + D) ^ 2⌉₊, fun m i s hs q hq => ?_⟩
  set k := ⌈K * (r + D) ^ 2⌉₊ with hk
  have h1 : ‖lv b1 b2 (q.2 - s)‖ ≤ r + D := by
    have e : lv b1 b2 (q.2 - s) =
        (lifted b1 b2 x q - lifted b1 b2 x (i, s)) - (x q.1 - x i) := by
      rw [lifted_eq, lifted_eq, lv_sub]; abel
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add hq (hDij _ _))
  have h2 := (hsb (q.2 - s)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) h1 2) hK.le)
  have key : ∀ z : ℤ, (z : ℝ) ^ 2 ≤ K * (r + D) ^ 2 → |z| ≤ (k : ℤ) := by
    intro z hz
    have h4 : |(z : ℝ)| ≤ (z : ℝ) ^ 2 := by
      rcases eq_or_ne z 0 with h | h
      · simp [h]
      have h5 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs h
      rw [← sq_abs]; exact le_self_pow₀ h5 two_ne_zero
    have h6 := h4.trans (hz.trans (Nat.le_ceil _))
    rw [← hk] at h6
    exact_mod_cast h6
  have a1 := abs_le.mp (key (q.2 - s).1 (by linarith [sq_nonneg (((q.2 - s).2 : ℤ) : ℝ)]))
  have a2 := abs_le.mp (key (q.2 - s).2 (by linarith [sq_nonneg (((q.2 - s).1 : ℤ) : ℝ)]))
  rw [Prod.fst_sub] at a1
  rw [Prod.snd_sub] at a2
  rw [deepS, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hs
  have h7 : q.2.1.toNat < m := by omega
  have h8 : q.2.2.toNat < m := by omega
  refine ⟨(blockEquiv N m).symm (q.1, (⟨q.2.1.toNat, h7⟩, ⟨q.2.2.toNat, h8⟩)), ?_⟩
  rw [Equiv.apply_symm_apply]
  unfold blockEmb
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> change ((Int.toNat _ : ℕ) : ℤ) = _ <;> omega

/-- A limit argument: if `n (m - 2k)² ≤ C (m² P + K m)` for all large `m` then `n ≤ C P`. -/
lemma le_of_block_bound {n C P K : ℝ} (k : ℕ) (hC : 0 ≤ C)
    (h : ∀ m : ℕ, 2 * k ≤ m → n * ((m : ℝ) - 2 * k) ^ 2 ≤ C * ((m : ℝ) ^ 2 * P + K * m)) :
    n ≤ C * P := by
  have h0 := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hl : Tendsto (fun m : ℕ => n * (1 - 2 * k * (1 / (m : ℝ))) ^ 2) atTop
      (𝓝 (n * (1 - 2 * k * 0) ^ 2)) := ((h0.const_mul _).const_sub 1 |>.pow 2).const_mul n
  have hr : Tendsto (fun m : ℕ => C * (P + K * (1 / (m : ℝ)))) atTop (𝓝 (C * (P + K * 0))) :=
    ((h0.const_mul K).const_add P).const_mul C
  simp only [mul_zero, sub_zero, one_pow, mul_one, add_zero] at hl hr
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [eventually_ge_atTop (2 * k), eventually_gt_atTop 0] with m hm hm0
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have h1 := h m hm
  have h2 : 0 < (m : ℝ) ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ h2
  have e1 : n * (1 - 2 * k * (1 / (m : ℝ))) ^ 2 * (m : ℝ) ^ 2 =
      n * ((m : ℝ) - 2 * k) ^ 2 := by field_simp
  have e2 : C * (P + K * (1 / (m : ℝ))) * (m : ℝ) ^ 2 = C * ((m : ℝ) ^ 2 * P + K * m) := by
    field_simp
  rw [e1, e2]; exact h1

/-- Counting over deep translates. -/
lemma deep_count (m k : ℕ) (hm : 2 * k ≤ m) (A : Finset (Fin N)) (Bm : Finset (Fin (N * (m * m))))
    (h : ∀ i ∈ A, ∀ s ∈ deepS m k, ∀ l, blockEmb m (blockEquiv N m l) = (i, s) → l ∈ Bm)
    (hsur : ∀ i, ∀ s ∈ deepS m k, ∃ l, blockEmb m (blockEquiv N m l) = (i, s)) :
    A.card * (m - 2 * k) ^ 2 ≤ Bm.card := by
  classical
  rw [← deepS_card hm, ← Finset.card_product]
  have hex : ∀ p ∈ A ×ˢ deepS m k, ∃ l ∈ Bm, blockEmb m (blockEquiv N m l) = p := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    obtain ⟨l, hl⟩ := hsur p.1 p.2 h2
    exact ⟨l, h p.1 h1 p.2 h2 l hl, hl⟩
  refine Finset.card_le_card_of_surjOn (fun l => blockEmb m (blockEquiv N m l)) (fun p hp => ?_)
  obtain ⟨l, hl, e⟩ := hex p hp
  exact ⟨l, hl, e⟩

lemma deep_surj (m k : ℕ) (i : Fin N) (s : ℤ × ℤ) (hs : s ∈ deepS m k) :
    ∃ l : Fin (N * (m * m)), blockEmb m (blockEquiv N m l) = (i, s) := by
  have h := deepS_subset m k hs
  rw [blockS, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at h
  have h7 : s.1.toNat < m := by omega
  have h8 : s.2.toNat < m := by omega
  refine ⟨(blockEquiv N m).symm (i, (⟨s.1.toNat, h7⟩, ⟨s.2.toNat, h8⟩)), ?_⟩
  rw [Equiv.apply_symm_apply]
  unfold blockEmb
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change ((s.1.toNat : ℕ) : ℤ) = s.1; omega
  · change ((s.2.toNat : ℕ) : ℤ) = s.2; omega

open Classical in
/-- Proposition H for periodic configurations. -/
theorem nonhex_per_le (D : AuxData) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 20) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (b1 b2 : ℤ × ℤ), b1.1 * b2.2 - b1.2 * b2.1 ≠ 0 →
      ∀ x : Fin N → Plane, Function.Injective (lifted b1 b2 x) →
      ((Finset.univ.filter fun i => ¬ IsHex δ (lifted b1 b2 x) (i, 0)).card : ℝ) ≤
        K * perExcess b1 b2 x := by
  obtain ⟨K, hK, hnon⟩ := nonhex_le D hδ hδ1
  refine ⟨K, hK, fun N b1 b2 hdet x hx => ?_⟩
  obtain ⟨K2, hK2⟩ := block_excess_le hdet x hx
  obtain ⟨k, hk⟩ := near_in_block hdet x (13 / 10 * aLJ)
  set A := Finset.univ.filter fun i => ¬ IsHex δ (lifted b1 b2 x) (i, 0) with hA
  refine le_of_block_bound (K := K2) k hK.le (fun m hm => ?_)
  set y := blockConf b1 b2 x m with hy
  set Bm := Finset.univ.filter fun l => ¬ IsHex δ y l with hBm
  have h1 : A.card * (m - 2 * k) ^ 2 ≤ Bm.card := by
    refine deep_count m k hm A Bm (fun i hi s hs l hl => ?_) (fun i s hs => deep_surj m k i s hs)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hex => (Finset.mem_filter.mp hi).2 ?_⟩
    obtain ⟨Q, ν, h⟩ := hex
    refine isHex_shift (s := s) ⟨Q, fun p => blockEmb m (blockEquiv N m (ν p)), ?_, ?_⟩
    · intro p hp
      obtain ⟨c1, c2⟩ := h.near p hp
      refine ⟨fun e => c1 ?_, ?_⟩
      · rw [← hl] at e
        exact (blockEquiv N m).injective (blockEmb_injective m e)
      · rw [← hl]; exact c2
    · intro j hj hd
      obtain ⟨l', hl'⟩ := hk m i s hs j hd
      have hne : l' ≠ l := fun e => hj (by rw [← hl', e, hl])
      have hd' : ‖y l' - y l‖ ≤ 13 / 10 * aLJ := by
        change ‖lifted b1 b2 x (blockEmb m (blockEquiv N m l')) -
          lifted b1 b2 x (blockEmb m (blockEquiv N m l))‖ ≤ _
        rw [hl', hl]; exact hd
      obtain ⟨p, hp, e⟩ := h.cover l' hne hd'
      exact ⟨p, hp, by rw [e, hl']⟩
  have h2 := hnon _ y (blockConf_injective hx m)
  have h3 : (A.card : ℝ) * ((m : ℝ) - 2 * k) ^ 2 ≤ Bm.card := by
    have : ((A.card * (m - 2 * k) ^ 2 : ℕ) : ℝ) ≤ Bm.card := by exact_mod_cast h1
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hm, Nat.cast_mul, Nat.cast_two] at this
  exact h3.trans (h2.trans (mul_le_mul_of_nonneg_left (hK2 m) hK.le))

/-- A linear bound for free configurations holds for periodic ones with the same constant. -/
theorem periodic_of_free {R ε C : ℝ} (hC : 0 < C)
    (hS1 : ∀ (N : ℕ) (x : Fin N → Plane), Function.Injective x → (nBad R ε x : ℝ) ≤ C * excess x)
    (hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0) (x : Fin N → Plane)
    (hx : Function.Injective (lifted b1 b2 x)) :
    (Nat.card {i : Fin N // ¬ Good R ε (lifted b1 b2 x) (i, 0)} : ℝ) ≤
      C * perExcess b1 b2 x := by
  classical
  obtain ⟨K2, hK2⟩ := block_excess_le hdet x hx
  obtain ⟨k, hk⟩ := near_in_block hdet x R
  set A := Finset.univ.filter fun i => ¬ Good R ε (lifted b1 b2 x) (i, 0) with hA
  have e : (Nat.card {i : Fin N // ¬ Good R ε (lifted b1 b2 x) (i, 0)} : ℝ) = A.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [e]
  refine le_of_block_bound (K := K2) k hC.le (fun m hm => ?_)
  set y := blockConf b1 b2 x m with hy
  set Bm := Finset.univ.filter fun l => ¬ Good R ε y l with hBm
  have h1 : A.card * (m - 2 * k) ^ 2 ≤ Bm.card := by
    refine deep_count m k hm A Bm (fun i hi s hs l hl => ?_) (fun i s hs => deep_surj m k i s hs)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hg => (Finset.mem_filter.mp hi).2 ?_⟩
    obtain ⟨Q, π, c1, c2⟩ := hg
    refine good_shift (s := s) ⟨Q, fun p => blockEmb m (blockEquiv N m (π p)), ?_, ?_⟩
    · intro p hp
      rw [← hl]; exact c1 p hp
    · intro j hj
      obtain ⟨l', hl'⟩ := hk m i s hs j hj
      have hd' : ‖y l' - y l‖ ≤ R := by
        change ‖lifted b1 b2 x (blockEmb m (blockEquiv N m l')) -
          lifted b1 b2 x (blockEmb m (blockEquiv N m l))‖ ≤ _
        rw [hl', hl]; exact hj
      obtain ⟨p, hp, e⟩ := c2 l' hd'
      exact ⟨p, hp, show blockEmb m (blockEquiv N m (π p)) = j by rw [e, hl']⟩
  have h2 := hS1 _ y (blockConf_injective hx m)
  have h3 : (A.card : ℝ) * ((m : ℝ) - 2 * k) ^ 2 ≤ Bm.card := by
    have : ((A.card * (m - 2 * k) ^ 2 : ℕ) : ℝ) ≤ Bm.card := by exact_mod_cast h1
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hm, Nat.cast_mul, Nat.cast_two] at this
  have e2 : (nBad R ε y : ℝ) = Bm.card := by
    unfold nBad
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [e2] at h2
  exact h3.trans (h2.trans (mul_le_mul_of_nonneg_left (hK2 m) hC.le))

/-- Local order for periodic configurations. -/
theorem localOrderPeriodic_of_aux (D : AuxData) : LocalOrderPeriodic := by
  intro R ε hR hε
  obtain ⟨C, hC, hS1⟩ := localOrder_of_aux D R ε hR hε
  exact ⟨C, hC, fun _ _ _ hdet x hx => periodic_of_free hC hS1 hdet x hx⟩

/-- The pair energies are dominated by the excess per period. -/
lemma pair_le_perExcess (D : AuxData) (hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0)
    (x : Fin N → Plane) (hx : Function.Injective (lifted b1 b2 x))
    (T : Finset (Fin N × (ℤ × ℤ))) :
    ∑ i, ∑ q ∈ T, (if q = (i, 0) then 0 else
      V ‖x i - lifted b1 b2 x q‖ - hf D (x i - lifted b1 b2 x q)) ≤
      2 * perExcess b1 b2 x := by
  classical
  obtain ⟨K2, hK2⟩ := block_excess_le hdet x hx
  -- the reach of `T`
  set r : ℝ := ∑ i : Fin N, ∑ q ∈ T, ‖lifted b1 b2 x q - x i‖ with hr
  obtain ⟨k, hk⟩ := near_in_block hdet x r
  set wI : Fin N → Fin N × (ℤ × ℤ) → ℝ := fun i q => if q = (i, 0) then 0 else
    V ‖x i - lifted b1 b2 x q‖ - hf D (x i - lifted b1 b2 x q) with hwI
  set S : ℝ := ∑ i, ∑ q ∈ T, wI i q with hS
  have hwI0 : ∀ i q, 0 ≤ wI i q := by
    intro i q
    simp only [hwI]
    split
    · exact le_rfl
    rename_i h
    refine sub_nonneg.mpr (hf_le D (sub_ne_zero.mpr fun e => h (hx ?_)))
    rw [← e, lifted_zero]
  change S ≤ 2 * perExcess b1 b2 x
  have key : S ≤ 2 * perExcess b1 b2 x := by
    refine le_of_block_bound (K := K2) k (C := 2) (by norm_num) (fun m hm => ?_)
    set y := blockConf b1 b2 x m with hy
    have hyi := blockConf_injective (b1 := b1) (b2 := b2) hx m
    have h1 := sum_phi_le D y
    have h2 : S * ((m : ℝ) - 2 * k) ^ 2 ≤ ∑ l, phi D y l := by
      -- restrict to deep particles and to the neighbours in `T`
      have hphi : ∀ i, ∀ s ∈ deepS m k, ∀ l, blockEmb m (blockEquiv N m l) = (i, s) →
          ∑ q ∈ T, wI i q ≤ phi D y l := by
        intro i s hs l hl
        have hmem : ∀ q ∈ T, ∃ l' : Fin (N * (m * m)),
            blockEmb m (blockEquiv N m l') = tr s q := by
          intro q hq
          refine hk m i s hs (tr s q) ?_
          have e : lifted b1 b2 x (tr s q) - lifted b1 b2 x (i, s) = lifted b1 b2 x q - x i := by
            have : (i, s) = tr s (i, (0 : ℤ × ℤ)) := by rw [tr_apply, zero_add]
            rw [this, lifted_tr, lifted_tr, lifted_zero, add_sub_add_right_eq_sub]
          rw [e, hr]
          have a1 := Finset.single_le_sum (f := fun q => ‖lifted b1 b2 x q - x i‖)
            (fun _ _ => norm_nonneg _) hq
          have a2 := Finset.single_le_sum (f := fun i => ∑ q ∈ T, ‖lifted b1 b2 x q - x i‖)
            (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
          exact a1.trans a2
        choose f hf' using hmem
        set fT : Fin N × (ℤ × ℤ) → Fin (N * (m * m)) := fun q =>
          if h : q ∈ T then f q h else l with hfT
        have hfTv : ∀ q ∈ T, blockEmb m (blockEquiv N m (fT q)) = tr s q := by
          intro q hq
          simp only [hfT]
          rw [dif_pos hq]; exact hf' q hq
        have hterm : ∀ q ∈ T, wI i q = if fT q = l then 0 else
            V ‖y l - y (fT q)‖ - hf D (y l - y (fT q)) := by
          intro q hq
          have e1 : y l - y (fT q) = x i - lifted b1 b2 x q := by
            change lifted b1 b2 x (blockEmb m (blockEquiv N m l)) -
              lifted b1 b2 x (blockEmb m (blockEquiv N m (fT q))) = _
            have : (i, s) = tr s (i, (0 : ℤ × ℤ)) := by rw [tr_apply, zero_add]
            rw [hl, hfTv q hq, this, lifted_tr, lifted_tr, lifted_zero,
              add_sub_add_right_eq_sub]
          have e2 : fT q = l ↔ q = (i, 0) := by
            constructor
            · intro h
              have h3 := hfTv q hq
              rw [h, hl] at h3
              have h4 : (i, s) = tr s (i, (0 : ℤ × ℤ)) := by rw [tr_apply, zero_add]
              rw [h4] at h3
              exact ((tr s).injective h3).symm
            · intro h
              refine (blockEquiv N m).injective (blockEmb_injective m ?_)
              rw [hfTv q hq, hl, h, tr_apply, zero_add]
          simp only [hwI, e2, e1]
        have hinj : Set.InjOn fT T := by
          intro a ha b hb e
          have h3 := hfTv a ha
          rw [e, hfTv b hb] at h3
          exact ((tr s).injective h3).symm
        rw [Finset.sum_congr rfl hterm,
          ← Finset.sum_image (f := fun l' => if l' = l then (0 : ℝ) else
            V ‖y l - y l'‖ - hf D (y l - y l')) hinj]
        unfold phi
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun l' hl' => ?_) (fun l' hl' _ => ?_)
        · exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hl').2, Finset.mem_univ _⟩
        · exact term_nonneg D hyi (Finset.ne_of_mem_erase hl').symm
      set g : Fin N × (Fin m × Fin m) → ℝ := fun p => phi D y ((blockEquiv N m).symm p) with hg
      have h3 : ∑ l, phi D y l = ∑ p, g p :=
        (Equiv.sum_comp (blockEquiv N m).symm (phi D y)).symm
      set G : Fin N × (ℤ × ℤ) → ℝ := fun q =>
        if h : ∃ p, blockEmb m p = q then g h.choose else 0 with hG
      have hGe : ∀ p, G (blockEmb m p) = g p := by
        intro p
        have h : ∃ p', blockEmb (N := N) m p' = blockEmb m p := ⟨p, rfl⟩
        simp only [hG]
        rw [dif_pos h]
        exact congrArg g (blockEmb_injective m h.choose_spec)
      have h4 : ∑ p, g p = ∑ i, ∑ s ∈ blockS m, G (i, s) := by
        rw [← sum_block m G]
        exact Finset.sum_congr rfl fun p _ => (hGe p).symm
      have hG0 : ∀ q, 0 ≤ G q := by
        intro q
        simp only [hG]
        split
        · exact phi_nonneg D hyi _
        · exact le_rfl
      have h5 : ∀ i, ((m : ℝ) - 2 * k) ^ 2 * ∑ q ∈ T, wI i q ≤ ∑ s ∈ blockS m, G (i, s) := by
        intro i
        have h6 : ∀ s ∈ deepS m k, ∑ q ∈ T, wI i q ≤ G (i, s) := by
          intro s hs
          obtain ⟨l, hl⟩ := deep_surj m k i s hs
          have h7 : G (i, s) = phi D y l := by
            rw [← hl, hGe, hg]
            simp
          rw [h7]; exact hphi i s hs l hl
        have h8 := Finset.sum_le_sum h6
        rw [Finset.sum_const, deepS_card hm, nsmul_eq_mul, Nat.cast_pow, Nat.cast_sub hm,
          Nat.cast_mul, Nat.cast_two] at h8
        exact h8.trans (Finset.sum_le_sum_of_subset_of_nonneg (deepS_subset m k)
          (fun s _ _ => hG0 _))
      have h9 := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => h5 i
      rw [← Finset.mul_sum, ← hS, ← h4, ← h3] at h9
      linarith
    have h10 := h2.trans h1
    have h11 := hK2 m
    linarith
  exact key

end LJ.Local
