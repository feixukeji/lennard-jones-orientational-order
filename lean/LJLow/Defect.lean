import LJLow.Frz
import LJLocal.GenPer
import LJLocal.GenLocal

/-!
# The number of points which are not hexagonal: free and periodic configurations

At the optimal spacing the number of points which are not `1/50`-hexagonal is at most a constant times
the excess.  For free configurations this is Theorem 1.4 of [P]; for periodic configurations it is
obtained from large blocks.
-/

open MeasureTheory Set Filter Topology

namespace LJ.Low

open LJ LJ.Gen
open LJ.Local (cross Hexagonal HexAt card_nonhex_gen)

lemma cross_smul (c : ℝ) (u v : Plane) : cross (c • u) (c • v) = c ^ 2 * cross u v := by
  unfold LJ.Local.cross; simp only [PiLp.smul_apply, smul_eq_mul]; ring

/-- From the definition used in [P], for the configuration rescaled to spacing `aLJ`. -/
lemma hexS_of_hexagonal {a θ : ℝ} (ha : 0 < a) {κ : Type*} {x : κ → Plane}
    (hx : Function.Injective x) {i : κ} (h : Hexagonal θ (resc a x) i) : HexS a θ (range x) (x i) := by
  obtain ⟨ν, h⟩ := h
  have hA := aLJ_pos
  set c := aLJ / a with hc
  have hc0 : 0 < c := by positivity
  have hca : c * a = aLJ := by rw [hc]; field_simp
  have hn : ∀ j k, ‖resc a x j - resc a x k‖ = c * ‖x j - x k‖ := fun j k => by
    unfold resc; rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc0.le]
  have hq : ∀ j k, |‖resc a x j - resc a x k‖ ^ 2 - aLJ ^ 2| ≤ θ * aLJ ^ 2 →
      |‖x j - x k‖ ^ 2 - a ^ 2| ≤ θ * a ^ 2 := fun j k h1 => by
    rw [hn, ← hca, mul_pow, mul_pow, ← mul_sub, abs_mul, abs_of_pos (by positivity)] at h1
    refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) (show 0 < c ^ 2 by positivity)
    ring
  refine ⟨fun k => x (ν k), fun k => ⟨mem_range_self _, fun e => h.ne k (hx e)⟩, ?_, fun k => hq _ _ (h.len k),
    fun k => hq _ _ (h.side k), fun k => ?_⟩
  · rintro _ ⟨j, rfl⟩ hj hd
    obtain ⟨k, hk⟩ := h.cover j (fun e => hj (by rw [e])) (by
      rw [hn, ← hca, show 13 / 10 * (c * a) = c * (13 / 10 * a) by ring]
      exact mul_le_mul_of_nonneg_left hd hc0.le)
    exact ⟨k, congrArg x hk⟩
  · have h1 := h.ccw k
    unfold resc at h1
    rw [← smul_sub, ← smul_sub, cross_smul] at h1
    exact pos_of_mul_pos_right h1 (by positivity)

/-- Translations. -/
lemma HexS.translate {ℓ θ : ℝ} {Y : Set Plane} {p : Plane} (v : Plane) (h : HexS ℓ θ Y p) :
    HexS ℓ θ ((· + v) '' Y) (p + v) := by
  obtain ⟨ν, h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun k => ν k + v, fun k => ⟨mem_image_of_mem _ (h1 k).1, fun e => (h1 k).2 (add_right_cancel e)⟩,
    ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩ hne hd
    dsimp only at hne hd ⊢
    rw [add_sub_add_right_eq_sub] at hd
    obtain ⟨k, hk⟩ := h2 q hq (fun e => hne (by rw [e])) hd
    exact ⟨k, by rw [hk]⟩
  · dsimp only; rw [add_sub_add_right_eq_sub]; exact h3 k
  · dsimp only; rw [add_sub_add_right_eq_sub]; exact h4 k
  · dsimp only; rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]; exact h5 k

/-- Hexagonality in a subset which contains all near points. -/
lemma HexS.of_subset {ℓ θ : ℝ} {Y Y' : Set Plane} {p : Plane} (hs : Y' ⊆ Y)
    (hnear : ∀ q ∈ Y, ‖q - p‖ ≤ 13 / 10 * ℓ → q ∈ Y') (h : HexS ℓ θ Y' p) : HexS ℓ θ Y p := by
  obtain ⟨ν, h1, h2, h3, h4, h5⟩ := h
  exact ⟨ν, fun k => ⟨hs (h1 k).1, (h1 k).2⟩, fun q hq hne hd => h2 q (hnear q hq hd) hne hd, h3, h4, h5⟩

section

variable {m n : ℝ} (hn : 2 < n) (hm : n < m)

include hn hm

/-- The linear bound for free configurations. -/
theorem k2_free : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (N : ℕ) (x : Fin N → Plane), Function.Injective x →
    ∀ T : Finset (Fin N), (∀ i ∈ T, ¬ HexS (spacing m n) (1 / 50) (range x) (x i)) →
      c₀ * T.card ≤ Gen.excess m n x := by
  classical
  obtain ⟨K, hK, h⟩ := card_nonhex_gen (pair hn hm)
  have ha := spacing_pos hn hm
  refine ⟨(K * ((1 / 50 : ℝ) ^ 2)⁻¹)⁻¹, by positivity, fun N x hx T hT => ?_⟩
  have h1 := h (1 / 50) (by norm_num) le_rfl N (resc (spacing m n) x) (resc_injective ha hx)
  rw [sq_resc ha, ← excess_eq hn hm hx] at h1
  have h2 : (T.card : ℝ) ≤ (Finset.univ.filter fun i => ¬ Hexagonal (1 / 50) (resc (spacing m n) x) i).card := by
    refine Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hh => hT i hi (hexS_of_hexagonal ha hx hh)⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  exact h2.trans h1

/-- The linear bound for periodic configurations. -/
theorem k2_per : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (C : PeriodicConfig) (T : Finset (Fin C.n)),
    (∀ i ∈ T, ¬ HexS (spacing m n) (1 / 50) (range (pY C)) (C.pts i)) →
      c₀ * T.card ≤ C.n * (Gen.perEnergy m n C - Gen.e m n) := by
  classical
  obtain ⟨c₀, hc₀, hfree⟩ := k2_free hn hm
  have ha := spacing_pos hn hm
  set a := spacing m n with hadef
  refine ⟨c₀, hc₀, fun C T hT => ?_⟩
  -- near points have small index differences
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ (i j : Fin C.n) (d : ℤ × ℤ),
      ‖C.pts j - C.pts i + pv C d‖ ≤ 13 / 10 * a → supN d ≤ k := by
    have hf : (⋃ i : Fin C.n, ⋃ j : Fin C.n, {d | ‖C.pts j - C.pts i + pv C d‖ ≤ 13 / 10 * a}).Finite :=
      Set.finite_iUnion fun i => Set.finite_iUnion fun j => finite_pv C _ _
    refine ⟨hf.toFinset.sup supN, fun i j d hd => Finset.le_sup (f := supN) ?_⟩
    rw [hf.mem_toFinset]; exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hd⟩⟩
  have hshift : ∀ (i : Fin C.n) (s : ℤ × ℤ), HexS a (1 / 50) (range (pY C)) (pY C (i, s)) →
      HexS a (1 / 50) (range (pY C)) (C.pts i) := by
    intro i s h
    have h1 := h.translate (pv C (-s))
    have e1 : (· + pv C (-s)) '' range (pY C) = range (pY C) := by
      ext z
      constructor
      · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
        exact ⟨(q.1, q.2 + -s), by dsimp only; unfold pY; rw [pv_add]; abel⟩
      · rintro ⟨q, rfl⟩
        refine ⟨pY C (q.1, q.2 + s), ⟨_, rfl⟩, ?_⟩
        dsimp only; unfold pY; dsimp only
        rw [add_assoc, ← pv_add, add_neg_cancel_right]
    have e2 : pY C (i, s) + pv C (-s) = C.pts i := by
      unfold pY; dsimp only
      rw [add_assoc, ← pv_add, add_neg_cancel, pv_zero, add_zero]
    rwa [e1, e2] at h1
  -- counting in blocks
  have hcount : ∀ M : ℕ, 2 * k ≤ M → c₀ * (T.card * ((M : ℝ) - 2 * k) ^ 2) ≤
      (M : ℝ) ^ 2 * (C.n * (Gen.perEnergy m n C - Gen.e m n)) + bdT C m n M / 2 := by
    intro M hM
    refine le_trans ?_ (blk_excess_le C hn hm M)
    set D : Finset (ℤ × ℤ) := Finset.Ico (k : ℤ) (M - k) ×ˢ Finset.Ico (k : ℤ) (M - k) with hD
    have hDc : D.card = (M - 2 * k) ^ 2 := by
      have : ((M : ℤ) - k - k).toNat = M - 2 * k := by omega
      simp [hD, this, pow_two]
    have hsub : ∀ i, ∀ s ∈ D, (i, s) ∈ blk C M := fun i s hs => by
      simp only [hD, Finset.mem_product, Finset.mem_Ico] at hs
      simp only [blk, block, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Ico]
      omega
    set U : Finset (Fin (blk C M).card) := (T ×ˢ D).attach.image fun q => (blk C M).equivFin
      ⟨q.1, hsub q.1.1 q.1.2 (Finset.mem_product.mp q.2).2⟩ with hU
    have hUc : (U.card : ℝ) = T.card * ((M : ℝ) - 2 * k) ^ 2 := by
      rw [hU, Finset.card_image_of_injective _ fun q q' h => ?_, Finset.card_attach,
        Finset.card_product, hDc]
      · push_cast [Nat.cast_sub hM]; ring
      · have h1 := congrArg Subtype.val ((blk C M).equivFin.injective h)
        exact Subtype.ext h1
    rw [← hUc]
    refine hfree _ (blkConf C M) (blkConf_injective C M) U fun l hl hh => ?_
    obtain ⟨⟨⟨i, s⟩, hq⟩, -, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨hi, hs⟩ := Finset.mem_product.mp hq
    have e1 : blkConf C M ((blk C M).equivFin ⟨(i, s), hsub i s hs⟩) = pY C (i, s) := by
      unfold blkConf; rw [Equiv.symm_apply_apply]
    rw [e1] at hh
    refine hT i hi (hshift i s (hh.of_subset ?_ ?_))
    · rintro _ ⟨l, rfl⟩; exact ⟨_, rfl⟩
    · rintro _ ⟨q, rfl⟩ hd
      have g4 : supN (q.2 - s) ≤ k := hk i q.1 _ (by rw [← pY_sub]; exact hd)
      have g5 : q ∈ blk C M := by
        simp only [hD, Finset.mem_product, Finset.mem_Ico] at hs
        unfold supN at g4
        have g6 := (max_le_iff.mp g4).1
        have g7 := (max_le_iff.mp g4).2
        rw [Prod.fst_sub] at g6
        rw [Prod.snd_sub] at g7
        simp only [blk, block, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Ico]
        omega
      exact ⟨(blk C M).equivFin ⟨q, g5⟩, by unfold blkConf; rw [Equiv.symm_apply_apply]⟩
  -- limit
  have h1 : Tendsto (fun M : ℕ => c₀ * (T.card * (1 - 2 * (k : ℝ) * (1 / (M : ℝ))) ^ 2)) atTop
      (𝓝 (c₀ * (T.card * (1 - 2 * (k : ℝ) * 0) ^ 2))) :=
    ((((tendsto_one_div_atTop_nhds_zero_nat.const_mul _).const_sub 1).pow 2).const_mul _).const_mul _
  have h2 : Tendsto (fun M : ℕ => C.n * (Gen.perEnergy m n C - Gen.e m n) +
      bdT C m n M / (M : ℝ) ^ 2 / 2) atTop (𝓝 (C.n * (Gen.perEnergy m n C - Gen.e m n) + 0 / 2)) :=
    ((bdT_tendsto C hn hm).div_const 2).const_add _
  have h3 := le_of_tendsto_of_tendsto h1 h2 (by
    filter_upwards [eventually_ge_atTop (2 * k + 1)] with M hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have h4 := hcount M (by omega)
    have e1 : c₀ * (T.card * (1 - 2 * (k : ℝ) * (1 / (M : ℝ))) ^ 2) =
        c₀ * (T.card * ((M : ℝ) - 2 * k) ^ 2) / (M : ℝ) ^ 2 := by field_simp
    rw [e1, div_le_iff₀ (by positivity)]
    refine h4.trans (le_of_eq ?_)
    field_simp)
  simpa using h3

/-- Free configurations at the optimal spacing. -/
theorem isCfg_free (P : SPair m n (spacing m n)) (hP0 : P.K.k 0 = 0) : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (N : ℕ) (x : Fin N → Plane), Function.Injective x →
      IsCfg P c₀ (range x) (Gen.excess m n x) := by
  classical
  obtain ⟨c₀, hc₀, hfree⟩ := k2_free hn hm
  have ha := spacing_pos hn hm
  refine ⟨c₀, hc₀, fun N x hx => ⟨fun G hr hG hG0 => ?_, fun T hT => ?_⟩⟩
  · have hi := hr.integrable
    refine ⟨fun z => ∑ i, 1 * G.F (z - x i), continuous_finsetSum _ fun k _ =>
      continuous_const.mul (G.continuous_F.comp (continuous_id.sub continuous_const)), fun z => ?_,
      (G.plancherel hi (fun _ => 1) x).1, fun T hT => ?_⟩
    · have h4 := (Equiv.ofInjective _ hx).symm.hasSum_iff.mpr (hasSum_fintype fun i => G.F (z - x i))
      simp only [one_mul]
      refine h4.congr_fun fun p => ?_
      have := Equiv.apply_ofInjective_symm hx p
      simp only [Function.comp_apply]
      rw [this]
    · have h1 : 2 * Gen.excess m n x = ∑ i, ∑ j ∈ Finset.univ.erase i, P.w (x i - x j) +
          ∑ i, ∑ j, 1 * 1 * P.K.F (x i - x j) := by
        have e1 : 2 * Gen.energy m n x = ∑ i, ∑ j ∈ Finset.univ.erase i, Gen.V m n ‖x i - x j‖ := by
          unfold Gen.energy
          rw [← sum_erase_eq_two (fun i j => Gen.V m n (dist (x i) (x j))) (fun i j => by rw [dist_comm])]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [dist_eq_norm]
        have e2 : 2 * Gen.e m n = -P.K.F 0 := by
          have h2 := P.siteSum_eq hn hm ha
          have h3 : P.cst = 0 := by unfold SPair.cst; rw [hP0, mul_zero]
          rw [h3, zero_sub] at h2
          rw [← h2]
          unfold Gen.e siteSum; ring
        have e3 : ∀ i, ∑ j, 1 * 1 * P.K.F (x i - x j) =
            ∑ j ∈ Finset.univ.erase i, P.K.F (x i - x j) + P.K.F 0 := fun i => by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), sub_self]; simp only [one_mul]
        unfold Gen.excess
        rw [mul_sub, e1, show 2 * (N * Gen.e m n) = N * (2 * Gen.e m n) by ring, e2,
          Finset.sum_congr rfl fun i _ => e3 i, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg, sub_neg_eq_add, ← add_assoc,
          ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [P.V_eq_add]; ring
      rw [h1]
      refine add_le_add ?_ (P.K.quad_ge G hi hG (fun _ => 1) x)
      have h2 : ∑ i, ∑ j ∈ Finset.univ.erase i, P.w (x i - x j) =
          ∑ r ∈ (Finset.univ : Finset (Fin N)).offDiag, P.w (x r.1 - x r.2) := by
        rw [Finset.sum_sigma']
        refine Finset.sum_bij' (fun r _ => (r.1, r.2)) (fun r _ => ⟨r.1, r.2⟩) ?_ ?_ ?_ ?_ ?_
        · intro r hr
          exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
            (Finset.ne_of_mem_erase (Finset.mem_sigma.mp hr).2).symm⟩
        · intro r hr
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr
            ⟨(Finset.mem_offDiag.mp hr).2.2.symm, Finset.mem_univ _⟩⟩
        · intro r _; rfl
        · intro r _; rfl
        · intro r _; rfl
      rw [h2]
      have h3 : T ⊆ (Finset.univ : Finset (Fin N)).offDiag.image fun r => (x r.1, x r.2) :=
        fun q hq => by
          obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, hij⟩ := hT q hq
          exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,
            Finset.mem_univ _, fun e => hij (by rw [← hi, ← hj]; exact congrArg x e)⟩, Prod.ext hi hj⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg h3 fun q hq _ => ?_).trans (le_of_eq ?_)
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
        exact P.w_nonneg (sub_ne_zero.mpr fun e => (Finset.mem_offDiag.mp hr).2.2 (hx e))
      · exact Finset.sum_image fun r _ r' _ h =>
          Prod.ext (hx (congrArg Prod.fst h)) (hx (congrArg Prod.snd h))
  · set T' : Finset (Fin N) := T.preimage x hx.injOn with hT'
    have h1 : T'.card = T.card := by
      rw [hT', Finset.card_preimage]
      congr 1
      exact Finset.filter_true_of_mem fun p hp => (hT p hp).1
    rw [← h1]
    exact hfree N x hx T' fun i hi => (hT _ (Finset.mem_preimage.mp hi)).2

end

end LJ.Low
