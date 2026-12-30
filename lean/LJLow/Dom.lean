import LJLow.DefFrz

/-!
# Frozen boundary conditions at spacing `ℓ ≤ a`

The sharp pair at spacing `ℓ` dominates a multiple of the rescaled sharp pair at the optimal spacing.
Hence the linear bound for the number of points which are not hexagonal passes to all `ℓ ≤ a`.
-/

open MeasureTheory Set Filter Topology

namespace LJ.Low

open LJ LJ.Gen
open OAI.SharpPlanar (b b_pos)

/-- Scaling of hexagonality. -/
lemma HexS.scale {ℓ θ : ℝ} {Y : Set Plane} {p : Plane} {r : ℝ} (hr : 0 < r) (h : HexS ℓ θ Y p) :
    HexS (r * ℓ) θ ((fun z => r • z) '' Y) (r • p) := by
  obtain ⟨ν, h1, h2, h3, h4, h5⟩ := h
  have hn : ∀ u v : Plane, ‖r • u - r • v‖ = r * ‖u - v‖ := fun u v => by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
  have hq : ∀ u v : Plane, |‖u - v‖ ^ 2 - ℓ ^ 2| ≤ θ * ℓ ^ 2 →
      |‖r • u - r • v‖ ^ 2 - (r * ℓ) ^ 2| ≤ θ * (r * ℓ) ^ 2 := fun u v h => by
    rw [hn, mul_pow, mul_pow, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    calc r ^ 2 * |‖u - v‖ ^ 2 - ℓ ^ 2| ≤ r ^ 2 * (θ * ℓ ^ 2) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  refine ⟨fun k => r • ν k, fun k => ⟨mem_image_of_mem _ (h1 k).1, fun e =>
    (h1 k).2 (smul_right_injective _ hr.ne' e)⟩, ?_, fun k => hq _ _ (h3 k), fun k => hq _ _ (h4 k),
    fun k => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩ hne hd
    dsimp only at hne hd ⊢
    rw [hn, show 13 / 10 * (r * ℓ) = r * (13 / 10 * ℓ) by ring] at hd
    obtain ⟨k, hk⟩ := h2 q hq (fun e => hne (by rw [e])) (le_of_mul_le_mul_left hd hr)
    exact ⟨k, by rw [hk]⟩
  · dsimp only
    rw [← smul_sub, ← smul_sub, cross_smul]
    exact mul_pos (by positivity) (h5 k)

lemma triPoint_scale (r ℓ : ℝ) (p : ℤ × ℤ) : triPoint (r * ℓ) p = r • triPoint ℓ p := by
  ext i; fin_cases i <;> simp [triPoint] <;> ring

section

variable {m n ℓ : ℝ} (hn : 2 < n) (hm : n < m)

include hn hm

/-- The sharp pair at spacing `ℓ` and its comparison with the optimal spacing. -/
theorem exists_spair_dom (hℓ : 0 < ℓ) (hℓa : ℓ ≤ spacing m n) :
    ∃ (S : SPair m n ℓ) (Sa : SPair m n (spacing m n)) (t : ℝ), 0 < t ∧ Sa.K.k 0 = 0 ∧
      (ℓ = spacing m n → S.K.k 0 = 0) ∧
      (∀ x : Plane, x ≠ 0 → t * Sa.w ((spacing m n / ℓ) • x) ≤ S.w x) ∧
      ∀ {κ : Type} [Fintype κ] (c : κ → ℝ) (u : κ → Plane),
        t * ∑ k, ∑ l, c k * c l * Sa.K.F ((spacing m n / ℓ) • (u k - u l)) ≤
          ∑ k, ∑ l, c k * c l * S.K.F (u k - u l) := by
  have ha := spacing_pos hn hm
  rcases hℓa.eq_or_lt with rfl | hlt
  · obtain ⟨S, hS⟩ := exists_spair_opt hn hm
    refine ⟨S, S, 1, one_pos, hS, fun _ => hS, fun x _ => ?_, fun c u => ?_⟩
    · rw [div_self ha.ne', one_smul, one_mul]
    · simp only [div_self ha.ne', one_smul, one_mul]; exact le_rfl
  obtain ⟨P, hS, h0⟩ := exists_prof (pair hn hm)
  obtain ⟨P₁⟩ := exists_pureProf (q := m / 2) (by linarith)
  have hmn : 0 < m - n := by linarith
  set a := spacing m n with hadef
  set t := ℓ ^ (-n) / a ^ (-n) with ht
  have h1 : 0 < ℓ ^ (-n) := Real.rpow_pos_of_pos hℓ _
  have h2 : 0 < a ^ (-n) := Real.rpow_pos_of_pos ha _
  have h3 : 0 < a ^ (-m) := Real.rpow_pos_of_pos ha _
  have h4 : 0 < ℓ ^ (-m) := Real.rpow_pos_of_pos hℓ _
  have ht0 : 0 < t := div_pos h1 h2
  set β := n * (ℓ ^ (-m) - t * a ^ (-m)) / (m - n) with hβ
  have hβ0 : 0 < β := by
    have h5 : a ^ (-(m - n)) < ℓ ^ (-(m - n)) := Real.rpow_lt_rpow_of_neg hℓ hlt (by linarith)
    have e1 : a ^ (-m) = a ^ (-(m - n)) * a ^ (-n) := by
      rw [← Real.rpow_add ha]; congr 1; ring
    have e2 : ℓ ^ (-m) = ℓ ^ (-(m - n)) * ℓ ^ (-n) := by
      rw [← Real.rpow_add hℓ]; congr 1; ring
    have h6 : t * a ^ (-m) < ℓ ^ (-m) := by
      rw [ht, e1, e2, div_mul_eq_mul_div, div_lt_iff₀ h2]
      nlinarith [mul_pos h1 h2, mul_lt_mul_of_pos_right h5 (mul_pos h1 h2)]
    have : 0 < n := by linarith
    have := sub_pos.mpr h6
    positivity
  have hU : ∀ x : Plane, x ≠ 0 → Gen.V m n ‖x‖ =
      t * (pair hn hm).v (‖x‖ ^ 2 / ℓ ^ 2) + β * (‖x‖ ^ 2 / ℓ ^ 2) ^ (-(m / 2)) := fun x hx => by
    rw [V_scaled hℓ hx]
    set s := ‖x‖ ^ 2 / ℓ ^ 2
    unfold PowPair.v pair
    dsimp only
    rw [← hadef, hβ, ht]
    field_simp
    ring
  set S := SPair.ofProf hℓ ((P.smul t ht0).add (P₁.smul β hβ0)) ((hS.smul t ht0).add _) hU with hSd
  set Sa := SPair.ofProf (spacing_pos hn hm) P hS fun x hx => V_eq hn hm (norm_pos_iff.mpr hx) with hSa
  have hsc : ∀ x : Plane, ‖(a / ℓ) • x‖ ^ 2 / a ^ 2 = ‖x‖ ^ 2 / ℓ ^ 2 := fun x => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have hF : ∀ x, S.K.F x = t * Sa.K.F ((a / ℓ) • x) + β * (P₁.ker hℓ).F x := fun x => by
    change (Prof.ker _ hℓ).F x = t * (P.ker ha).F _ + _
    rw [Prof.ker_F, Prof.ker_F, Prof.ker_F, hsc]; rfl
  refine ⟨S, Sa, t, ht0, ?_, fun h => absurd h hlt.ne, fun x hx => ?_, fun c u => ?_⟩
  · change _ * P.g _ = 0
    rw [norm_zero, zero_pow two_ne_zero, mul_zero, h0, mul_zero]
  · have hx' : (a / ℓ) • x ≠ 0 := smul_ne_zero (by positivity) hx
    have h5 : Gen.V m n ‖(a / ℓ) • x‖ = (pair hn hm).v (‖x‖ ^ 2 / ℓ ^ 2) := by
      rw [V_eq hn hm (norm_pos_iff.mpr hx'), hsc]
    have h6 := norm_pos_iff.mpr hx
    have h7 := P₁.le (‖x‖ ^ 2 / ℓ ^ 2) (by positivity)
    unfold SPair.w
    rw [hF, h5, hU x hx, Prof.ker_F]
    nlinarith [mul_le_mul_of_nonneg_left h7 hβ0.le]
  · have h5 := (P₁.ker hℓ).quad_nonneg (fun ξ => by
      have hb := b_pos
      have := P₁.g_nonneg (ℓ ^ 2 * b ^ 2 * ‖ξ‖ ^ 2) (by positivity)
      change 0 ≤ ℓ ^ 2 * b * P₁.g _
      positivity) c u
    have h6 : ∑ k, ∑ l, c k * c l * S.K.F (u k - u l) =
        t * ∑ k, ∑ l, c k * c l * Sa.K.F ((a / ℓ) • (u k - u l)) +
          β * ∑ k, ∑ l, c k * c l * (P₁.ker hℓ).F (u k - u l) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [hF]; ring
    rw [h6]
    have := mul_nonneg hβ0.le h5
    linarith

/-- The sharp pair used in the sequel: all frozen configurations satisfy `IsCfg`. -/
theorem exists_good (hℓ : 0 < ℓ) (hℓa : ℓ ≤ spacing m n) : ∃ S : SPair m n ℓ,
    (ℓ = spacing m n → S.K.k 0 = 0) ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (Λ : Finset (ℤ × ℤ)) {ι : Type} [Fintype ι] (x : ι → Plane),
      Function.Injective (Sum.elim x fun p : {p : ℤ × ℤ // p ∉ Λ} => triPoint ℓ p.1) →
      IsCfg S c₀ (SPair.frY ℓ Λ x) (S.dB Λ x) := by
  classical
  have H1 := exists_spair_dom hn hm hℓ hℓa
  have H2 := k2_frozen_opt hn hm
  have ha := spacing_pos hn hm
  generalize spacing m n = a at *
  obtain ⟨S, Sa, t, ht, hSa, hSk, hw, hq⟩ := H1
  obtain ⟨c₀, hc₀, hk2⟩ := H2
  set r := a / ℓ with hr
  have hr0 : 0 < r := by positivity
  have hra : r * ℓ = a := by rw [hr]; field_simp
  refine ⟨S, hSk, t * c₀, by positivity, fun Λ ι _ x hx =>
    ⟨fun G hG1 hG2 hG3 => S.k1_frozen hn hm hℓ hx G hG1 hG2 hG3, fun T hT => ?_⟩⟩
  have hinj := smul_right_injective Plane hr0.ne'
  have htri : ∀ p, triPoint a p = r • triPoint ℓ p := fun p => by rw [← hra, triPoint_scale]
  have hel : (Sum.elim (fun i => r • x i) fun p : {p : ℤ × ℤ // p ∉ Λ} => triPoint a p.1) =
      (fun z : Plane => r • z) ∘ Sum.elim x fun p : {p : ℤ × ℤ // p ∉ Λ} => triPoint ℓ p.1 := by
    funext k; rcases k with i | p
    · rfl
    · exact htri p.1
  have hx' : Function.Injective
      (Sum.elim (fun i => r • x i) fun p : {p : ℤ × ℤ // p ∉ Λ} => triPoint a p.1) := by
    rw [hel]; exact hinj.comp hx
  have hY : SPair.frY a Λ (fun i => r • x i) = (fun z : Plane => r • z) '' SPair.frY ℓ Λ x := by
    unfold SPair.frY; rw [hel, range_comp]
  -- comparison of the excesses
  have h1 : t * Sa.dB Λ (fun i => r • x i) ≤ S.dB Λ x := by
    have e1 := Sa.dB_identity hn hm ha Λ (fun i => r • x i)
    have e2 := S.dB_identity hn hm hℓ Λ x
    have h2 := hq (SPair.sgn Λ ι) (SPair.spt ℓ Λ x)
    have h3 : ∀ k l, SPair.spt a Λ (fun i => r • x i) k - SPair.spt a Λ (fun i => r • x i) l =
        r • (SPair.spt ℓ Λ x k - SPair.spt ℓ Λ x l) := by
      have : ∀ k, SPair.spt a Λ (fun i => r • x i) k = r • SPair.spt ℓ Λ x k := fun k => by
        rcases k with i | p
        · rfl
        · exact htri p.1
      intro k l; rw [this, this, smul_sub]
    simp only [h3] at e1
    have h4 : t * Sa.phiB Λ (fun i => r • x i) ≤ S.phiB Λ x := by
      unfold SPair.phiB
      have g1 : ∀ i, ∀ j ∈ Finset.univ.erase i, t * Sa.w (r • x i - r • x j) ≤ S.w (x i - x j) :=
        fun i j hj => by
          rw [← smul_sub]
          refine hw _ (sub_ne_zero.mpr fun e => (Finset.ne_of_mem_erase hj) ?_)
          exact (Sum.inl_injective (hx (show Sum.elim x _ (Sum.inl i) = Sum.elim x _ (Sum.inl j) from e))).symm
      have g2 : ∀ i, t * ∑' p : {p : ℤ × ℤ // p ∉ Λ}, Sa.w (r • x i - triPoint a p.1) ≤
          ∑' p : {p : ℤ × ℤ // p ∉ Λ}, S.w (x i - triPoint ℓ p.1) := fun i => by
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun p => ?_) (((Sa.summable_w ha _).subtype _).mul_left t)
          ((S.summable_w hℓ (x i)).subtype _)
        rw [htri, ← smul_sub]
        refine hw _ (sub_ne_zero.mpr fun e => ?_)
        exact absurd (hx (show Sum.elim x _ (Sum.inl i) = Sum.elim x _ (Sum.inr p) from e)) (by simp)
      have g3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum (g1 i)
      have g4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => g2 i
      simp only [← Finset.mul_sum] at g3 g4
      linarith
    have h5 : 2 * (t * Sa.dB Λ (fun i => r • x i)) = t * (2 * Sa.dB Λ fun i => r • x i) := by ring
    rw [e1, mul_add] at h5
    linarith
  refine le_trans ?_ h1
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ht.le
  have h5 := hk2 Sa hSa Λ (fun i => r • x i) hx' (T.image fun z => r • z) fun p hp => ?_
  · rwa [Finset.card_image_of_injective _ hinj] at h5
  · obtain ⟨q, hq', rfl⟩ := Finset.mem_image.mp hp
    refine ⟨by rw [hY]; exact mem_image_of_mem _ (hT q hq').1, fun hh => (hT q hq').2 ?_⟩
    have h6 := hh.scale (inv_pos.mpr hr0)
    rw [hY, image_image] at h6
    have e : ∀ z : Plane, r⁻¹ • r • z = z := fun z => inv_smul_smul₀ hr0.ne' z
    simp only [e, image_id'] at h6
    rwa [← hra, inv_mul_cancel_left₀ hr0.ne'] at h6

end

end LJ.Low
