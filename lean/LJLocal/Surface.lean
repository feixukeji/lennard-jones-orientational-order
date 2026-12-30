import LJLocal.Local

/-!
# Surface energy, and the consequences for the proportion of defective particles

The lower bound `c √N ≤ excess` uses a walking argument: from a hexagonal point one can go up
and right through neighbours until a point that is not hexagonal is reached.
-/

open Filter Topology

namespace LJ.Local

open LJ
open OAI.SharpPlanar (hexNat firstShell hexNat_pos)

/-! ### Lower bound -/

open Classical in
/-- `N ≤ C · #(non-hexagonal particles)²`. -/
lemma card_le_sq_nonhex : ∃ M : ℝ, 0 < M ∧ ∀ (N : ℕ) (x : Fin N → Plane),
    Function.Injective x → 1 ≤ N →
    (N : ℝ) ≤ M * ((Finset.univ.filter fun i => ¬ IsHex (1 / 20) x i).card : ℝ) ^ 2 := by
  have ha := aLJ_pos
  obtain ⟨Kp, hKp, _, _, hcount⟩ := packing_all (show 0 < aLJ / 2 by positivity)
  set M : ℝ := Kp * (1 + (2 * aLJ) ^ 2) ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M + 1, by positivity, fun N x hx hN => ?_⟩
  set I := Finset.univ.filter fun i => ¬ IsHex (1 / 20) x i with hI
  set H := Finset.univ.filter fun i => IsHex (1 / 20) x i with hH
  have hmemI : ∀ j, ¬ IsHex (1 / 20) x j → j ∈ I := fun j h =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have h01 := fun i => walk le_rfl x 0 1 (Or.inl ⟨rfl, rfl⟩) i
  have h10 := fun i => walk le_rfl x 1 0 (Or.inr ⟨rfl, rfl⟩) i
  choose yy hy hy' using h01
  choose zz hz hz' using h10
  have hfib : ∀ u ∈ I, ∀ v ∈ I,
      ((H.filter fun i => (yy i, zz i) = (u, v)).card : ℝ) ≤ M := by
    intro u _ v _
    set T := H.filter fun i => (yy i, zz i) = (u, v) with hT
    set w : Plane := !₂[x u 0, x v 1] with hw
    refine hcount T x (fun k hk l _ hkl => ?_) w (2 * aLJ) (by positivity) (fun i hi => ?_)
    · obtain ⟨Q, ν, h⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
      have h1 := h.dist_lower le_rfl hkl.symm
      rw [norm_sub_rev] at h1
      linarith
    have he := (Finset.mem_filter.mp hi).2
    rw [Prod.mk.injEq] at he
    have c0 := hy' i
    have c1 := hz' i
    rw [he.1] at c0
    rw [he.2] at c1
    have w0 : w 0 = x u 0 := by simp [hw]
    have w1 : w 1 = x v 1 := by simp [hw]
    have d0 : |(x i - w) 0| ≤ 21 / 20 * aLJ := by
      rw [PiLp.sub_apply, w0, abs_sub_comm]; exact c0
    have d1 : |(x i - w) 1| ≤ 21 / 20 * aLJ := by
      rw [PiLp.sub_apply, w1, abs_sub_comm]; exact c1
    have e0 := pow_le_pow_left₀ (abs_nonneg _) d0 2
    have e1 := pow_le_pow_left₀ (abs_nonneg _) d1 2
    rw [sq_abs] at e0 e1
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [norm_sq_coord]
    nlinarith [sq_nonneg aLJ]
  have hHc : (H.card : ℝ) ≤ (I.card : ℝ) ^ 2 * M := by
    have hmaps : ∀ i ∈ H, (yy i, zz i) ∈ I ×ˢ I := fun i _ =>
      Finset.mem_product.mpr ⟨hmemI _ (hy i), hmemI _ (hz i)⟩
    have h1 := Finset.card_eq_sum_card_fiberwise hmaps
    have h2 : (H.card : ℝ) = ∑ q ∈ I ×ˢ I, ((H.filter fun i => (yy i, zz i) = q).card : ℝ) := by
      exact_mod_cast h1
    have h3 := Finset.sum_le_sum (s := I ×ˢ I)
      (f := fun q => ((H.filter fun i => (yy i, zz i) = q).card : ℝ)) (g := fun _ => M)
      (fun q hq => hfib q.1 (Finset.mem_product.mp hq).1 q.2 (Finset.mem_product.mp hq).2)
    rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul, ← sq] at h3
    rw [h2]; exact h3
  have hI1 : 1 ≤ I.card := by
    refine Finset.card_pos.mpr ?_
    have i0 : Fin N := ⟨0, hN⟩
    exact ⟨yy i0, hmemI _ (hy i0)⟩
  have hsum : H.card + I.card = N := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (fun i => IsHex (1 / 20) x i)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hN' : (N : ℝ) = H.card + I.card := by exact_mod_cast hsum.symm
  have hI1' : (1 : ℝ) ≤ I.card := by exact_mod_cast hI1
  have h4 : (I.card : ℝ) ≤ (I.card : ℝ) ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_left (by linarith) hI1'
  nlinarith

/-- Lower bound for the surface energy. -/
lemma surface_lower (D : AuxData) : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ∀ x : Fin N → Plane,
    Function.Injective x → c * Real.sqrt N ≤ excess x := by
  classical
  obtain ⟨M, hM, hsq⟩ := card_le_sq_nonhex
  obtain ⟨K, hK, hnon⟩ := nonhex_le D (show (0 : ℝ) < 1 / 20 by norm_num) le_rfl
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  refine ⟨(Real.sqrt M * K)⁻¹, by positivity, fun N hN x hx => ?_⟩
  have h1 := hsq N x hx hN
  have h2 := hnon N x hx
  have h3 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_mul hM.le, Real.sqrt_sq (Nat.cast_nonneg _)] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_left h2 hsM.le)
  rw [inv_mul_le_iff₀ (by positivity), mul_assoc]
  exact h4

/-! ### Upper bound -/

/-- The reference configuration: rows of length `⌊√N⌋` of the optimal lattice. -/
noncomputable def refConf (N : ℕ) : Fin N → Plane := fun k => ev (refIdx N k)

lemma refIdx_injective {N : ℕ} : Function.Injective (refIdx N) := by
  intro k l h
  unfold refIdx at h
  rw [Prod.mk.injEq] at h
  have h1 : (k : ℕ) % N.sqrt = (l : ℕ) % N.sqrt := by exact_mod_cast h.1
  have h2 : (k : ℕ) / N.sqrt = (l : ℕ) / N.sqrt := by exact_mod_cast h.2
  refine Fin.ext ?_
  rw [← Nat.div_add_mod (k : ℕ) N.sqrt, ← Nat.div_add_mod (l : ℕ) N.sqrt, h1, h2]

lemma refConf_injective {N : ℕ} : Function.Injective (refConf N) :=
  (triPoint_injective aLJ_pos.ne').comp refIdx_injective

lemma W_hexNat_bound : ∃ C : ℝ, 0 < C ∧ ∀ d : ℤ × ℤ,
    |W (hexNat d)| ≤ C * ((1 + (d.1 : ℝ) ^ 2)⁻¹ * gm d) ∧
    |W (hexNat d)| ≤ C * ((1 + (d.2 : ℝ) ^ 2)⁻¹ * gm d) := by
  have ha := aLJ_pos
  obtain ⟨CV, hCV, hV⟩ := abs_V_le
  set κ : ℝ := min 1 (aLJ ^ 2 / 2) with hκ
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  refine ⟨CV * (κ ^ 3)⁻¹, by positivity, fun d => ?_⟩
  have key : ∀ A B : ℝ, A = 1 + (d.1 : ℝ) ^ 2 → B = 1 + (d.2 : ℝ) ^ 2 →
      |W (hexNat d)| ≤ CV * (κ ^ 3)⁻¹ * (A⁻¹ * (A⁻¹ * B⁻¹)) ∧
      |W (hexNat d)| ≤ CV * (κ ^ 3)⁻¹ * (B⁻¹ * (A⁻¹ * B⁻¹)) := by
    intro A B hA hB
    have hA1 : 1 ≤ A := by rw [hA]; nlinarith [sq_nonneg (d.1 : ℝ)]
    have hB1 : 1 ≤ B := by rw [hB]; nlinarith [sq_nonneg (d.2 : ℝ)]
    have hA0 : 0 < A := by linarith
    have hB0 : 0 < B := by linarith
    by_cases hd : d = 0
    · have : W (hexNat d) = 0 := by rw [hd, hexNat_zero', Nat.cast_zero, W_zero]
      rw [this, abs_zero]
      constructor <;> positivity
    have hr : aLJ / 2 ≤ ‖ev d‖ := le_trans (by linarith) (aLJ_le_norm_ev hd)
    have h1 := hV _ hr
    rw [show V ‖ev d‖ = W (hexNat d) from V_norm_triPoint d] at h1
    set R := 1 + ‖ev d‖ ^ 2 with hR
    have hn : aLJ ^ 2 * (((d.1 : ℝ) ^ 2 + (d.2 : ℝ) ^ 2) / 2) ≤ ‖ev d‖ ^ 2 := by
      rw [norm_ev_sq]
      exact mul_le_mul_of_nonneg_left (hexNat_ge_half d) (sq_nonneg _)
    have hk1 : κ ≤ 1 := min_le_left _ _
    have hk2 : κ ≤ aLJ ^ 2 / 2 := min_le_right _ _
    have f1 : κ * A ≤ R := by
      have m1 := mul_le_mul_of_nonneg_right hk2 (sq_nonneg (d.1 : ℝ))
      have m2 := mul_nonneg (sq_nonneg aLJ) (sq_nonneg (d.2 : ℝ))
      rw [hA, hR]; linarith
    have f2 : κ * B ≤ R := by
      have m1 := mul_le_mul_of_nonneg_right hk2 (sq_nonneg (d.2 : ℝ))
      have m2 := mul_nonneg (sq_nonneg aLJ) (sq_nonneg (d.1 : ℝ))
      rw [hB, hR]; linarith
    have hR0 : 0 < R := by positivity
    have step : ∀ P : ℝ, 0 < P → κ ^ 3 * P ≤ R ^ 3 → |W (hexNat d)| ≤ CV * (κ ^ 3)⁻¹ * P⁻¹ := by
      intro P hP h
      refine h1.trans ?_
      rw [mul_assoc, ← mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h) hCV.le
    have g1 := pow_le_pow_left₀ (by positivity) f1 2
    have g2 := pow_le_pow_left₀ (by positivity) f2 2
    constructor
    · have h3 : κ ^ 3 * (A * (A * B)) ≤ R ^ 3 := by
        have := mul_le_mul g1 f2 (by positivity) (by positivity)
        calc κ ^ 3 * (A * (A * B)) = (κ * A) ^ 2 * (κ * B) := by ring
          _ ≤ R ^ 2 * R := this
          _ = R ^ 3 := by ring
      have := step _ (by positivity) h3
      rwa [mul_inv, mul_inv] at this
    · have h3 : κ ^ 3 * (B * (A * B)) ≤ R ^ 3 := by
        have := mul_le_mul g2 f1 (by positivity) (by positivity)
        calc κ ^ 3 * (B * (A * B)) = (κ * B) ^ 2 * (κ * A) := by ring
          _ ≤ R ^ 2 * R := this
          _ = R ^ 3 := by ring
      have := step _ (by positivity) h3
      rwa [mul_inv, mul_inv] at this
  exact key _ _ rfl rfl

open Classical in
/-- Tail sums of the interaction over half planes. -/
lemma tail_bound : ∃ K : ℝ, 0 < K ∧ ∀ t : ℕ,
    (Summable fun d : ℤ × ℤ => if (t : ℤ) ≤ |d.1| then |W (hexNat d)| else 0) ∧
    (Summable fun d : ℤ × ℤ => if (t : ℤ) ≤ |d.2| then |W (hexNat d)| else 0) ∧
    (∑' d : ℤ × ℤ, if (t : ℤ) ≤ |d.1| then |W (hexNat d)| else 0) ≤ K * (1 + (t : ℝ) ^ 2)⁻¹ ∧
    (∑' d : ℤ × ℤ, if (t : ℤ) ≤ |d.2| then |W (hexNat d)| else 0) ≤ K * (1 + (t : ℝ) ^ 2)⁻¹ := by
  obtain ⟨C, hC, hW⟩ := W_hexNat_bound
  set G := ∑' d, gm d with hG
  have hG0 : 0 ≤ G := tsum_nonneg gm_nonneg
  refine ⟨C * G + 1, by positivity, fun t => ?_⟩
  have key : ∀ π : ℤ × ℤ → ℤ, (∀ d, |W (hexNat d)| ≤ C * ((1 + (π d : ℝ) ^ 2)⁻¹ * gm d)) →
      (Summable fun d : ℤ × ℤ => if (t : ℤ) ≤ |π d| then |W (hexNat d)| else 0) ∧
      (∑' d : ℤ × ℤ, if (t : ℤ) ≤ |π d| then |W (hexNat d)| else 0) ≤
        (C * G + 1) * (1 + (t : ℝ) ^ 2)⁻¹ := by
    intro π hπ
    have hb : ∀ d : ℤ × ℤ, (if (t : ℤ) ≤ |π d| then |W (hexNat d)| else 0) ≤
        C * (1 + (t : ℝ) ^ 2)⁻¹ * gm d := by
      intro d
      have := gm_nonneg d
      split
      swap
      · positivity
      rename_i h
      refine (hπ d).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ this) hC.le
      refine inv_anti₀ (by positivity) ?_
      have h1 : (t : ℝ) ≤ |(π d : ℝ)| := by exact_mod_cast h
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg t) h1 2
      rw [sq_abs] at h2
      linarith
    have hn : ∀ d : ℤ × ℤ, 0 ≤ (if (t : ℤ) ≤ |π d| then |W (hexNat d)| else 0) := by
      intro d; split
      · exact abs_nonneg _
      · exact le_rfl
    have hs : Summable fun d : ℤ × ℤ => C * (1 + (t : ℝ) ^ 2)⁻¹ * gm d :=
      summable_gm.mul_left _
    have hs' := Summable.of_nonneg_of_le hn hb hs
    refine ⟨hs', (hs'.tsum_le_tsum hb hs).trans ?_⟩
    rw [tsum_mul_left, ← hG]
    have h0 : (0 : ℝ) ≤ (1 + (t : ℝ) ^ 2)⁻¹ := by positivity
    nlinarith
  obtain ⟨a1, a2⟩ := key Prod.fst (fun d => (hW d).1)
  obtain ⟨b1, b2⟩ := key Prod.snd (fun d => (hW d).2)
  exact ⟨a1, b1, a2, b2⟩

lemma sum_inv_sq_le (n : ℕ) :
    ∑ t ∈ Finset.range n, (1 + ((t + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ ∑' m : ℤ, (1 + (m : ℝ) ^ 2)⁻¹ := by
  have h := summable_int_one_add_sq.sum_le_tsum
    ((Finset.range n).image fun t : ℕ => ((t + 1 : ℕ) : ℤ)) (fun m _ => by positivity)
  rw [Finset.sum_image (fun a _ b _ e => by
    have : a + 1 = b + 1 := by exact_mod_cast e
    omega)] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_)) h
  push_cast; ring

lemma excess_config_eq {N : ℕ} (p : Fin N → ℤ × ℤ) (hp : Function.Injective p) :
    2 * excess (fun k => ev (p k)) =
      ∑ k, ∑' d : ℤ × ℤ, (if p k - d ∈ Finset.univ.image p then 0 else |W (hexNat d)|) := by
  classical
  have hE : 2 * energy (fun k => ev (p k)) = ∑ k, ∑ l, W (hexNat (p k - p l)) := by
    rw [← sum_offdiag_eq_two_energy]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    split
    · rename_i h; rw [h, sub_self, hexNat_zero', Nat.cast_zero, W_zero]
    · exact V_dist_triPoint _ _
  have key : ∀ k, ∑ l, W (hexNat (p k - p l)) - 2 * eTri =
      ∑' d : ℤ × ℤ, (if p k - d ∈ Finset.univ.image p then 0 else |W (hexNat d)|) := by
    intro k
    set T : Finset (ℤ × ℤ) := Finset.univ.image (fun l => p k - p l) with hT
    have h1 : ∑ l, W (hexNat (p k - p l)) = ∑ d ∈ T, W (hexNat d) := by
      rw [hT, Finset.sum_image]
      intro a _ b _ e
      exact hp (sub_right_injective e)
    have hmem : ∀ d, p k - d ∈ Finset.univ.image p ↔ d ∈ T := by
      intro d
      simp only [hT, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨l, hl⟩; exact ⟨l, by rw [hl]; abel⟩
      · rintro ⟨l, hl⟩; exact ⟨l, by rw [← hl]; abel⟩
    have h2 := summable_W_all.sum_add_tsum_subtype_compl T
    rw [tsum_W_all] at h2
    have h3 : ∑' d : ℤ × ℤ, (if p k - d ∈ Finset.univ.image p then 0 else |W (hexNat d)|) =
        ∑' d : {d // d ∉ T}, -W (hexNat d.1) := by
      have e1 : ∑' d : {d // d ∉ T}, -W (hexNat d.1) =
          ∑' d : ℤ × ℤ, Set.indicator {d | d ∉ T} (fun d => -W (hexNat d)) d :=
        tsum_subtype {d | d ∉ T} (fun d => -W (hexNat d))
      rw [e1]
      refine tsum_congr fun d => ?_
      by_cases h : d ∈ T
      · rw [if_pos ((hmem d).mpr h), Set.indicator_of_notMem (by simpa using h)]
      · rw [if_neg (fun c => h ((hmem d).mp c)), Set.indicator_of_mem (by simpa using h),
          abs_of_nonpos (W_hex_nonpos d)]
    rw [h3, tsum_neg, h1]
    linarith
  unfold excess
  rw [mul_sub, hE]
  simp only [← key, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Upper bound for the excess of the reference configuration. -/
lemma excess_refConf_le : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    excess (refConf N) ≤ C * Real.sqrt N := by
  classical
  obtain ⟨K, hK, htail⟩ := tail_bound
  set B := K * ∑' m : ℤ, (1 + (m : ℝ) ^ 2)⁻¹ with hB
  have hB0 : 0 ≤ B := mul_nonneg hK.le (tsum_nonneg fun m => by positivity)
  set Wt := ∑' d : ℤ × ℤ, |W (hexNat d)| with hWt
  have hWs : Summable fun d : ℤ × ℤ => |W (hexNat d)| := summable_W_all.abs
  have hWt0 : 0 ≤ Wt := tsum_nonneg fun _ => abs_nonneg _
  refine ⟨8 * B + Wt + 1, by positivity, fun N hN => ?_⟩
  set m := N.sqrt with hm
  have hm1 : 1 ≤ m := Nat.le_sqrt'.mpr (by simpa using hN)
  set q := N / m with hq
  have hmm : m * m ≤ N := Nat.sqrt_le N
  have hNm : N < (m + 1) * (m + 1) := Nat.lt_succ_sqrt N
  have hqm : q ≤ m + 2 := by
    rw [hq]
    refine Nat.div_le_of_le_mul ?_
    have e1 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
    have e2 : m * (m + 2) = m * m + 2 * m := by ring
    omega
  set p : Fin N → ℤ × ℤ := refIdx N with hp
  set S : Finset (ℤ × ℤ) := Finset.univ.image p with hS
  set T : ℤ × ℤ → ℝ := fun c => ∑' d : ℤ × ℤ, (if c - d ∈ S then 0 else |W (hexNat d)|) with hT
  have hsumif : ∀ c, Summable fun d : ℤ × ℤ => (if c - d ∈ S then 0 else |W (hexNat d)|) := by
    intro c
    refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) hWs
    · split
      · exact le_rfl
      · exact abs_nonneg _
    · split
      · exact abs_nonneg _
      · exact le_rfl
  have hTW : ∀ c, T c ≤ Wt := by
    intro c
    refine (hsumif c).tsum_le_tsum (fun d => ?_) hWs
    split
    · exact abs_nonneg _
    · exact le_rfl
  have hT0 : ∀ c, 0 ≤ T c := by
    intro c
    refine tsum_nonneg fun d => ?_
    split
    · exact le_rfl
    · exact abs_nonneg _
  -- the full rows
  set R : Finset (ℤ × ℤ) := Finset.Ico (0 : ℤ) m ×ˢ Finset.Ico (0 : ℤ) q with hR
  have hmq : m * q ≤ N := Nat.mul_div_le N m
  have hmemS : ∀ c : ℕ, ∀ r : ℕ, c < m → r * m + c < N → ((c : ℤ), (r : ℤ)) ∈ S := by
    intro c r hc h
    refine Finset.mem_image.mpr ⟨⟨r * m + c, h⟩, Finset.mem_univ _, ?_⟩
    have e1 : (r * m + c) % m = c := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    have e2 : (r * m + c) / m = r := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < m),
        Nat.div_eq_of_lt hc, Nat.zero_add]
    rw [hp]; unfold refIdx
    rw [← hm]
    change ((((r * m + c) % m : ℕ) : ℤ), (((r * m + c) / m : ℕ) : ℤ)) = _
    rw [e1, e2]
  have hRS : R ⊆ S := by
    intro c hc
    rw [hR, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hc
    obtain ⟨⟨c1, c2⟩, r1, r2⟩ := hc
    obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le c1
    obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le r1
    have hu' : u < m := by omega
    have hv' : v < q := by omega
    have : v * m + u < N := by
      have h1 : (v + 1) * m ≤ q * m := Nat.mul_le_mul_right m hv'
      have h2 : q * m ≤ N := by rw [Nat.mul_comm]; exact hmq
      have h3 : (v + 1) * m = v * m + m := by ring
      omega
    have e : c = ((u : ℤ), (v : ℤ)) := Prod.ext hu hv
    rw [e]
    exact hmemS u v hu' this
  have hpart : (S \ R).card ≤ m := by
    have hsub : S \ R ⊆ (Finset.range m).image (fun c : ℕ => ((c : ℤ), (q : ℤ))) := by
      intro c hc
      rw [Finset.mem_sdiff] at hc
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hc.1
      rw [hp] at hk
      unfold refIdx at hk
      rw [← hm] at hk
      have h1 : (k : ℕ) % m < m := Nat.mod_lt _ (by omega)
      have h2 : (k : ℕ) / m ≤ q := Nat.div_le_div_right k.2.le
      have h3 : ¬ (k : ℕ) / m < q := by
        intro h
        refine hc.2 ?_
        rw [← hk, hR, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
        dsimp only
        refine ⟨⟨Int.natCast_nonneg _, ?_⟩, Int.natCast_nonneg _, ?_⟩
        · exact_mod_cast h1
        · exact_mod_cast h
      refine Finset.mem_image.mpr ⟨(k : ℕ) % m, Finset.mem_range.mpr h1, ?_⟩
      rw [← hk, show q = (k : ℕ) / m by omega]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  -- sums of the tails
  set t1 : ℕ → ℝ := fun t => ∑' d : ℤ × ℤ, if (t : ℤ) ≤ |d.1| then |W (hexNat d)| else 0 with ht1
  set t2 : ℕ → ℝ := fun t => ∑' d : ℤ × ℤ, if (t : ℤ) ≤ |d.2| then |W (hexNat d)| else 0 with ht2
  have hsumt : ∀ f : ℕ → ℝ, (∀ t, f t ≤ K * (1 + (t : ℝ) ^ 2)⁻¹) → ∀ n : ℕ,
      ∑ i ∈ Finset.range n, f (i + 1) ≤ B := by
    intro f hf n
    refine (Finset.sum_le_sum fun i _ => hf (i + 1)).trans ?_
    rw [← Finset.mul_sum, hB]
    exact mul_le_mul_of_nonneg_left (sum_inv_sq_le n) hK.le
  have hrefl : ∀ f : ℕ → ℝ, ∀ n : ℕ,
      ∑ i ∈ Finset.range n, f (n - i) = ∑ i ∈ Finset.range n, f (i + 1) := by
    intro f n
    rw [← Finset.sum_range_reflect (fun i => f (i + 1)) n]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    congr 1
    omega
  have hTR : ∀ c r : ℕ, c < m → r < q →
      T ((c : ℤ), (r : ℤ)) ≤ t1 (c + 1) + t1 (m - c) + (t2 (r + 1) + t2 (q - r)) := by
    intro c r hc hr
    have s1 := (htail (c + 1)).1
    have s2 := (htail (m - c)).1
    have s3 := (htail (r + 1)).2.1
    have s4 := (htail (q - r)).2.1
    simp only [ht1, ht2]
    rw [← s1.tsum_add s2, ← s3.tsum_add s4, ← (s1.add s2).tsum_add (s3.add s4)]
    refine (hsumif _).tsum_le_tsum (fun d => ?_) ((s1.add s2).add (s3.add s4))
    have n0 := abs_nonneg (W (hexNat d))
    have nn : ∀ P : Prop, [Decidable P] → 0 ≤ (if P then |W (hexNat d)| else 0) := by
      intro P _; split
      · exact n0
      · exact le_rfl
    split
    · exact add_nonneg (add_nonneg (nn _) (nn _)) (add_nonneg (nn _) (nn _))
    rename_i hd
    have hout : ((c : ℤ), (r : ℤ)) - d ∉ R := fun h => hd (hRS h)
    rw [hR, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hout
    simp only [Prod.fst_sub, Prod.snd_sub] at hout
    have : ((c + 1 : ℕ) : ℤ) ≤ |d.1| ∨ ((m - c : ℕ) : ℤ) ≤ |d.1| ∨
        ((r + 1 : ℕ) : ℤ) ≤ |d.2| ∨ ((q - r : ℕ) : ℤ) ≤ |d.2| := by
      have a1 := le_abs_self d.1
      have a2 := neg_le_abs d.1
      have a3 := le_abs_self d.2
      have a4 := neg_le_abs d.2
      omega
    have le1 : ∀ P : Prop, [Decidable P] → P → |W (hexNat d)| ≤ (if P then |W (hexNat d)| else 0) := by
      intro P _ h; rw [if_pos h]
    rcases this with h | h | h | h
    · have := le1 _ h
      linarith [nn (((m - c : ℕ) : ℤ) ≤ |d.1|), nn (((r + 1 : ℕ) : ℤ) ≤ |d.2|),
        nn (((q - r : ℕ) : ℤ) ≤ |d.2|)]
    · have := le1 _ h
      linarith [nn (((c + 1 : ℕ) : ℤ) ≤ |d.1|), nn (((r + 1 : ℕ) : ℤ) ≤ |d.2|),
        nn (((q - r : ℕ) : ℤ) ≤ |d.2|)]
    · have := le1 _ h
      linarith [nn (((c + 1 : ℕ) : ℤ) ≤ |d.1|), nn (((m - c : ℕ) : ℤ) ≤ |d.1|),
        nn (((q - r : ℕ) : ℤ) ≤ |d.2|)]
    · have := le1 _ h
      linarith [nn (((c + 1 : ℕ) : ℤ) ≤ |d.1|), nn (((m - c : ℕ) : ℤ) ≤ |d.1|),
        nn (((r + 1 : ℕ) : ℤ) ≤ |d.2|)]
  have hRsum : ∑ c ∈ R, T c ≤ (q : ℝ) * (2 * B) + (m : ℝ) * (2 * B) := by
    have e : ∑ c ∈ R, T c = ∑ c ∈ Finset.range m, ∑ r ∈ Finset.range q, T ((c : ℤ), (r : ℤ)) := by
      have hIco : ∀ n : ℕ, Finset.Ico (0 : ℤ) n =
          (Finset.range n).image (fun i : ℕ => (i : ℤ)) := by
        intro n
        ext z
        simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨z.toNat, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩
          omega
      rw [hR, Finset.sum_product, hIco m, Finset.sum_image (fun a _ b _ e => by exact_mod_cast e)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hIco q, Finset.sum_image (fun a _ b _ e => by exact_mod_cast e)]
    rw [e]
    have h1 : ∑ c ∈ Finset.range m, ∑ r ∈ Finset.range q, T ((c : ℤ), (r : ℤ)) ≤
        ∑ c ∈ Finset.range m, ∑ r ∈ Finset.range q,
          (t1 (c + 1) + t1 (m - c) + (t2 (r + 1) + t2 (q - r))) :=
      Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun r hr =>
        hTR c r (Finset.mem_range.mp hc) (Finset.mem_range.mp hr)
    refine h1.trans ?_
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    have u1 := hsumt t1 (fun t => (htail t).2.2.1) m
    have u2 := hsumt t2 (fun t => (htail t).2.2.2) q
    have v1 := hrefl t1 m
    have v2 := hrefl t2 q
    rw [v1, v2]
    have w1 := mul_le_mul_of_nonneg_left u1 (Nat.cast_nonneg (α := ℝ) q)
    have w2 := mul_le_mul_of_nonneg_left u2 (Nat.cast_nonneg (α := ℝ) m)
    linarith
  have htot : 2 * excess (refConf N) = ∑ c ∈ S, T c := by
    have := excess_config_eq p refIdx_injective
    change 2 * excess (fun k => ev (p k)) = _
    rw [this, hS, Finset.sum_image (fun a _ b _ e => refIdx_injective e)]
  have hsplit : ∑ c ∈ S, T c = ∑ c ∈ S \ R, T c + ∑ c ∈ R, T c := (Finset.sum_sdiff hRS).symm
  have hP : ∑ c ∈ S \ R, T c ≤ (m : ℝ) * Wt := by
    refine (Finset.sum_le_sum fun c _ => hTW c).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpart) hWt0
  have hmR : (m : ℝ) ≤ Real.sqrt N := by
    refine Real.le_sqrt_of_sq_le ?_
    have : m ^ 2 ≤ N := by rw [sq]; exact hmm
    exact_mod_cast this
  have hqR : (q : ℝ) ≤ 3 * m := by
    have : q ≤ 3 * m := by omega
    exact_mod_cast this
  have h5 := mul_le_mul_of_nonneg_right hqR (show 0 ≤ 2 * B by linarith)
  have h6 := mul_le_mul_of_nonneg_left hmR (show 0 ≤ 8 * B + Wt by positivity)
  have h7 := Real.sqrt_nonneg (N : ℝ)
  nlinarith

/-! ### Surface energy and small excess -/

lemma minEnergy_bounds (D : AuxData) (N : ℕ) :
    (∀ x : Fin N → Plane, Function.Injective x → minEnergy N ≤ energy x) ∧
    (∀ t : ℝ, (∀ x : Fin N → Plane, Function.Injective x → t ≤ energy x) → t ≤ minEnergy N) := by
  have hne : ((fun x : Fin N → Plane => energy x) '' {x | Function.Injective x}).Nonempty :=
    nonempty_config N
  refine ⟨fun x hx => ?_, fun t ht => ?_⟩
  · refine csInf_le ⟨N * eTri, ?_⟩ ⟨x, hx, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    have := excess_nonneg D hy
    unfold excess at this
    change (N : ℝ) * eTri ≤ energy y
    linarith
  · refine le_csInf hne ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ht y hy

/-- The surface energy is of order `√N`. -/
theorem surfaceEnergy_of_aux (D : AuxData) : SurfaceEnergy := by
  obtain ⟨c, hc, hlow⟩ := surface_lower D
  obtain ⟨C, hC, hup⟩ := excess_refConf_le
  refine ⟨c, C, hc, hC, fun N hN => ⟨hlow N hN, ?_, ?_⟩⟩
  · have := (minEnergy_bounds D N).2 (N * eTri + c * Real.sqrt N) (fun x hx => by
      have := hlow N hN x hx
      unfold excess at this
      linarith)
    linarith
  · have h1 := (minEnergy_bounds D N).1 (refConf N) refConf_injective
    have h2 := hup N hN
    unfold excess at h2
    linarith

/-- `o(N)` excess. -/
theorem smallExcess_of_aux (D : AuxData) : SmallExcess := by
  intro R ε hR hε x hx hsmall
  obtain ⟨C, hC, h1⟩ := localOrder_of_aux D R ε hR hε
  refine tendsto_order.2 ⟨fun t ht => Eventually.of_forall fun N =>
    lt_of_lt_of_le ht (by positivity), fun t ht => ?_⟩
  have hη : 0 < t / (2 * C) := by positivity
  filter_upwards [hsmall _ hη, eventually_gt_atTop 0] with N hN hN0
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have h2 := (h1 N (x N) (hx N)).trans (mul_le_mul_of_nonneg_left hN hC.le)
  have e : C * (t / (2 * C) * N) = t / 2 * N := by field_simp
  rw [e] at h2
  rw [div_lt_iff₀ hN']
  have := mul_lt_mul_of_pos_right (show t / 2 < t by linarith) hN'
  linarith

/-- Ground states. -/
theorem groundStates_of_aux (D : AuxData) : GroundStates := by
  intro R ε hR hε
  obtain ⟨C, hC, h1⟩ := localOrder_of_aux D R ε hR hε
  obtain ⟨C3, hC3, hup⟩ := excess_refConf_le
  refine ⟨C * (C3 + 1), by positivity, fun N hN x hx hmin => ?_⟩
  have h2 := (minEnergy_bounds D N).1 (refConf N) refConf_injective
  have h3 := hup N hN
  have hs : (1 : ℝ) ≤ Real.sqrt N := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [one_pow]; exact_mod_cast hN
  unfold excess at h3
  have h4 : excess x ≤ (C3 + 1) * Real.sqrt N := by
    unfold excess; nlinarith
  have := (h1 N x hx).trans (mul_le_mul_of_nonneg_left h4 hC.le)
  rwa [← mul_assoc] at this

end LJ.Local
