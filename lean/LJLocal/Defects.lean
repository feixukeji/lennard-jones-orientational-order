import LJLocal.Exact
import LJLocal.HardLat
import LJLocal.StatementHard

/-!
# Every configuration has at least `√(N/10)` defective points

If `R ≥ 1.3 a` and `ε ≤ a/201`, an `(R, ε)`-regular point is `1/50`-hexagonal, and Lemma 8.1 applies.
-/

open scoped Real

namespace LJ.Local

open LJ
open OAI.SharpPlanar (hexNat firstShell firstShell_iff)

lemma cross_abs_le (u v : Plane) : |cross u v| ≤ ‖u‖ * ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [cross_sq, mul_pow]
  linarith [sq_nonneg (inner ℝ u v)]

/-- An isometry preserves or reverses the orientation. -/
lemma cross_isometry (Q : Plane ≃ₗᵢ[ℝ] Plane) :
    (∀ u v, cross (Q u) (Q v) = cross u v) ∨ ∀ u v, cross (Q u) (Q v) = -cross u v := by
  set e0 : Plane := !₂[1, 0] with he0
  set e1 : Plane := !₂[0, 1] with he1
  have hdec : ∀ u : Plane, u = u 0 • e0 + u 1 • e1 := by
    intro u; ext i; fin_cases i <;> simp [he0, he1]
  have key : ∀ u v, cross (Q u) (Q v) = cross (Q e0) (Q e1) * cross u v := by
    intro u v
    have hu : Q u = u 0 • Q e0 + u 1 • Q e1 := by
      conv_lhs => rw [hdec u]
      rw [map_add, map_smul, map_smul]
    have hv : Q v = v 0 • Q e0 + v 1 • Q e1 := by
      conv_lhs => rw [hdec v]
      rw [map_add, map_smul, map_smul]
    rw [hu, hv]
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have h1 : cross (Q e0) (Q e1) ^ 2 = 1 := by
    have h2 : cross e0 e1 ^ 2 = 1 := by simp [cross, he0, he1]
    rw [← h2, cross_sq, cross_sq, Q.norm_map, Q.norm_map, Q.inner_map_map]
  have h3 : (cross (Q e0) (Q e1) - 1) * (cross (Q e0) (Q e1) + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h3 with h | h
  · left; intro u v; rw [key, sub_eq_zero.mp h, one_mul]
  · right; intro u v; rw [key, eq_neg_of_add_eq_zero_left h, neg_one_mul]

lemma cross_ev (p q : ℤ × ℤ) : cross (ev p) (ev q) = √3 / 2 * aLJ ^ 2 * (dt p q : ℤ) := by
  rw [cross, ev_apply0, ev_apply1, ev_apply0, ev_apply1, dt]
  push_cast; ring

/-- Regular points are hexagonal. -/
theorem hexagonal_of_good {κ : Type*} {R ε : ℝ} (hR : 1.3 * aLJ ≤ R) (hε : ε ≤ aLJ / 201)
    {x : κ → Plane} {i : κ} (h : Good R ε x i) : Hexagonal (1 / 50) x i := by
  have ha := aLJ_pos
  obtain ⟨Q, σ, h1, h2⟩ := h
  have hε' : ∀ p, ‖ev p‖ ≤ R + aLJ → ‖x (σ p) - x i - Q (ev p)‖ ≤ aLJ / 201 := fun p hp =>
    (h1 p hp).trans ((min_le_left _ _).trans hε)
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  have hmem : ∀ k, eu k ∈ firstShell := by decide
  have hu : ∀ k, ‖ev (eu k)‖ = aLJ := fun k => norm_ev_unit (hmem k)
  -- lattice points close to the origin
  have hshort : ∀ p : ℤ × ℤ, ‖ev p‖ ^ 2 < 3 * aLJ ^ 2 → p = 0 ∨ p ∈ firstShell := by
    intro p hp
    rw [norm_ev_sq, mul_comm, mul_lt_mul_iff_left₀ (by positivity)] at hp
    have h3 : hexNat p < 3 := by exact_mod_cast hp
    have h4 : hexNat p ≠ 2 := fun h => by
      have h5 := OAI.SharpPlanar.hexNat_residue p
      rw [h] at h5
      exact absurd h5 (by decide)
    rcases Nat.eq_zero_or_pos (hexNat p) with h5 | h5
    · left
      by_contra hne
      have := OAI.SharpPlanar.hexNat_pos hne
      omega
    · right; exact (firstShell_iff p).mp (by omega)
  -- the site of the centre
  have h0 : σ 0 = i := by
    obtain ⟨p, hp, hpi⟩ := h2 i (by rw [sub_self, norm_zero]; exact hR0)
    have h3 := hε' p hp
    rw [hpi, sub_self, zero_sub, norm_neg, Q.norm_map] at h3
    have h4 : p = 0 := by
      by_contra hne
      have h5 : aLJ ≤ ‖ev p‖ := norm_triPoint_ge ha ⟨p, hne⟩
      linarith
    rwa [h4] at hpi
  have hb : ∀ k, ‖ev (eu k)‖ ≤ R + aLJ := fun k => by rw [hu]; linarith
  have hd : ∀ k, ‖x (σ (eu k)) - x i - Q (ev (eu k))‖ ≤ aLJ / 201 := fun k => hε' _ (hb k)
  have hne : ∀ k, σ (eu k) ≠ i := by
    intro k hk
    have h3 := hd k
    rw [hk, sub_self, zero_sub, norm_neg, Q.norm_map, hu] at h3
    linarith
  have hcover : ∀ j, j ≠ i → ‖x j - x i‖ ≤ 13 / 10 * aLJ → ∃ k, σ (eu k) = j := by
    intro j hj hjx
    obtain ⟨p, hp, hpj⟩ := h2 j (hjx.trans (by norm_num at hR ⊢; linarith))
    have h3 := hε' p hp
    rw [hpj] at h3
    have h4 : ‖ev p‖ ≤ 1.31 * aLJ := by
      have h5 := norm_sub_norm_le (Q (ev p)) (x j - x i)
      rw [norm_sub_rev (Q (ev p)) (x j - x i), Q.norm_map] at h5
      norm_num; linarith
    have h5 : ‖ev p‖ ^ 2 < 3 * aLJ ^ 2 := by
      have h6 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      have h7 : 0 < aLJ ^ 2 := by positivity
      rw [mul_pow] at h6
      norm_num at h6 ⊢; linarith
    rcases hshort p h5 with h6 | h6
    · rw [h6, h0] at hpj; exact absurd hpj.symm hj
    · obtain ⟨k, rfl⟩ := eu_surj p h6
      exact ⟨k, hpj⟩
  -- squared lengths
  have hsq : ∀ (u z : Plane) (r : ℝ), ‖u‖ = aLJ → ‖z - u‖ ≤ r * aLJ → 0 ≤ r → r ≤ 2 / 201 →
      |‖z‖ ^ 2 - aLJ ^ 2| ≤ 1 / 50 * aLJ ^ 2 := by
    intro u z r hu hz hr0 hr
    have h3 : |‖z‖ - aLJ| ≤ r * aLJ := by
      rw [← hu]; exact (abs_norm_sub_norm_le z u).trans (hu ▸ hz)
    obtain ⟨h4, h5⟩ := abs_le.mp h3
    have h6 : r * aLJ ≤ 2 / 201 * aLJ := mul_le_mul_of_nonneg_right hr ha.le
    have h7 := pow_le_pow_left₀ (norm_nonneg z) (show ‖z‖ ≤ (1 + 2 / 201) * aLJ by linarith) 2
    have h8 := pow_le_pow_left₀ (by positivity) (show (1 - 2 / 201) * aLJ ≤ ‖z‖ by linarith) 2
    have h9 : 0 < aLJ ^ 2 := by positivity
    rw [mul_pow] at h7 h8
    rw [abs_le]
    constructor <;> linarith
  have hlen : ∀ k, |‖x (σ (eu k)) - x i‖ ^ 2 - aLJ ^ 2| ≤ 1 / 50 * aLJ ^ 2 := fun k =>
    hsq (Q (ev (eu k))) _ (1 / 201) (by rw [Q.norm_map, hu]) ((hd k).trans (by linarith))
      (by norm_num) (by norm_num)
  have hside : ∀ k l, eu k - eu l ∈ firstShell →
      |‖x (σ (eu k)) - x (σ (eu l))‖ ^ 2 - aLJ ^ 2| ≤ 1 / 50 * aLJ ^ 2 := by
    intro k l hkl
    refine hsq (Q (ev (eu k - eu l))) _ (2 / 201) (by rw [Q.norm_map, norm_ev_unit hkl]) ?_
      (by norm_num) le_rfl
    have e : x (σ (eu k)) - x (σ (eu l)) - Q (ev (eu k - eu l)) =
        (x (σ (eu k)) - x i - Q (ev (eu k))) - (x (σ (eu l)) - x i - Q (ev (eu l))) := by
      rw [ev_sub, map_sub]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith [hd k, hd l]
  -- orientation
  have hcr : ∀ k l, cross (Q (ev (eu k))) (Q (ev (eu l))) = √3 / 2 * aLJ ^ 2 →
      0 < cross (x (σ (eu k)) - x i) (x (σ (eu l)) - x i) := by
    intro k l hkl
    set u := Q (ev (eu k)) with hud
    set v := Q (ev (eu l)) with hvd
    set e := x (σ (eu k)) - x i - u with he
    set f := x (σ (eu l)) - x i - v with hf
    have hun : ‖u‖ = aLJ := by rw [hud, Q.norm_map, hu]
    have hvn : ‖v‖ = aLJ := by rw [hvd, Q.norm_map, hu]
    have e1 : cross (x (σ (eu k)) - x i) (x (σ (eu l)) - x i) =
        cross u v + cross u f + cross e v + cross e f := by
      have a1 : x (σ (eu k)) - x i = u + e := by rw [he]; abel
      have a2 : x (σ (eu l)) - x i = v + f := by rw [hf]; abel
      rw [a1, a2]
      simp only [cross, PiLp.add_apply]; ring
    have b1 := cross_abs_le u f
    have b2 := cross_abs_le e v
    have b3 := cross_abs_le e f
    have c1 : ‖u‖ * ‖f‖ ≤ aLJ * (aLJ / 201) := by
      rw [hun]; exact mul_le_mul_of_nonneg_left (hd l) ha.le
    have c2 : ‖e‖ * ‖v‖ ≤ aLJ / 201 * aLJ := by
      rw [hvn]; exact mul_le_mul_of_nonneg_right (hd k) ha.le
    have c3 : ‖e‖ * ‖f‖ ≤ aLJ / 201 * (aLJ / 201) :=
      mul_le_mul (hd k) (hd l) (norm_nonneg _) (by positivity)
    have h3 : (1.7 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    have h9 : 0 < aLJ ^ 2 := by positivity
    have h10 := mul_le_mul_of_nonneg_right h3 h9.le
    rw [e1, hkl]
    have d1 := (abs_le.mp (b1.trans c1)).1
    have d2 := (abs_le.mp (b2.trans c2)).1
    have d3 := (abs_le.mp (b3.trans c3)).1
    norm_num at h10
    nlinarith
  rcases cross_isometry Q with hQ | hQ
  · refine ⟨fun k => σ (eu k), hne, hcover, hlen, fun k => hside _ _ ?_, fun k => hcr _ _ ?_⟩
    · revert k; decide
    · have : dt (eu k) (eu (k + 1)) = 1 := by revert k; decide
      rw [hQ, cross_ev, this, Int.cast_one, mul_one]
  · refine ⟨fun k => σ (eu (-k)), fun k => hne _, fun j hj hjx => ?_, fun k => hlen _,
      fun k => hside _ _ ?_, fun k => hcr _ _ ?_⟩
    · obtain ⟨k, hk⟩ := hcover j hj hjx
      exact ⟨-k, by rw [neg_neg]; exact hk⟩
    · revert k; decide
    · have : dt (eu (-k)) (eu (-(k + 1))) = -1 := by revert k; decide
      rw [hQ, cross_ev, this]; push_cast; ring

/-- The lower bound for the number of defective points. -/
theorem defectsLower : DefectsLower := by
  classical
  intro R ε hR hε N hN x
  have h1 := card_le_ten_sq hN x
  have h2 : (Finset.univ.filter fun i => ¬ Hexagonal (1 / 50) x i).card ≤ nBad R ε x := by
    unfold nBad
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_le_card fun i hi => ?_
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, fun h => hi.2 (hexagonal_of_good hR hε h)⟩
  have h3 : ((Finset.univ.filter fun i => ¬ Hexagonal (1 / 50) x i).card : ℝ) ≤ nBad R ε x := by
    exact_mod_cast h2
  refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩
  rw [div_le_iff₀ (by norm_num)]
  have h4 := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2
  linarith

end LJ.Local
