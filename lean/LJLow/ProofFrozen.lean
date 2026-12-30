import LJLow.FrozenF
import LJLow.Bridge

/-!
# The harmonic free energy and equipartition: proofs for frozen boundary conditions

Proof of `HarmonicConstant`, `FrozenFreeEnergy` and `FrozenEquipartition` in `LJLow/StatementThermo.lean`.
-/

open MeasureTheory Set Filter Topology

namespace LJ.Low

open LJ LowStatement

/-- The parameter `b = β^(1/60)`. -/
lemma exists_b60 {b₁ β : ℝ} (hb₁ : 1 ≤ b₁) (hβ : b₁ ^ 60 ≤ β) : ∃ b, b₁ ≤ b ∧ b ^ 60 = β ∧ 60 * Real.log b = Real.log β := by
  have h1 : 1 ≤ b₁ ^ 60 := one_le_pow₀ hb₁
  have hβ0 : 0 ≤ β := by linarith
  refine ⟨β ^ (1 / 60 : ℝ), ?_, ?_, ?_⟩
  · have h2 := Real.rpow_le_rpow (by linarith) hβ (show (0 : ℝ) ≤ 1 / 60 by norm_num)
    rw [← Real.rpow_natCast b₁ 60, ← Real.rpow_mul (by linarith)] at h2
    norm_num at h2 ⊢
    exact h2
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hβ0]; norm_num
  · rw [Real.log_rpow (by linarith)]; ring

/-- **The iterated limits for a family of ensembles.** -/
theorem asymp {N : ℕ → ℕ} {Λ : ℝ → ℕ → Set Plane} {U : ∀ k, (Fin (N k) → Plane) → ℝ} {c : ℕ → ℝ} {θ : ℝ}
    {L : ℕ → Set (Set Plane)} (hΛ : ∀ β k, Λ β k ∈ L k) (hN : ∀ᶠ k in atTop, 0 < N k)
    (hE : ∀ᶠ k in atTop, ∀ A ∈ L k, Ens A (U k) (c k))
    (H : ∀ η : ℝ, 0 < η → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∀ᶠ k in atTop, ∀ A ∈ L k,
      |LZ A (U k) (c k) β + N k * Real.log β + N k * θ| ≤ η * N k) :
    IterLim (fun β k => (freeEnergy β (Λ β k) (U k) - c k - N k * (1 / β) * Real.log β - N k * (1 / β) * θ) /
      (N k * (1 / β))) ∧
    IterLim (fun β k => mean β (Λ β k) (U k) (fun x => U k x - c k) / (N k * (1 / β)) - 1) := by
  constructor
  · intro ε hε
    obtain ⟨β₀, hβ₀, h⟩ := H ε hε
    refine ⟨β₀, fun β hβ => ?_⟩
    have hb : 0 < β := by linarith
    filter_upwards [h β hβ, hN] with k hk hNk
    have hN' : (0 : ℝ) < N k := by exact_mod_cast hNk
    have h1 := hk _ (hΛ β k)
    have h2 := beta_free hb.ne' (Λ β k) (U k) (c k)
    have e : (freeEnergy β (Λ β k) (U k) - c k - N k * (1 / β) * Real.log β - N k * (1 / β) * θ) / (N k * (1 / β)) =
        -(LZ (Λ β k) (U k) (c k) β + N k * Real.log β + N k * θ) / N k := by
      rw [← neg_eq_iff_eq_neg.mpr h2]
      field_simp
      ring
    rw [e, abs_div, abs_neg, abs_of_pos hN', div_le_iff₀ hN']
    exact h1
  · intro ε hε
    obtain ⟨t, ht, ht1, hte⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ 4 * t ≤ ε :=
      ⟨min (1 / 2) (ε / 4), by positivity, min_le_left _ _, by linarith [min_le_right (1 / 2) (ε / 4)]⟩
    obtain ⟨β₀, hβ₀, h⟩ := H (t ^ 2) (by positivity)
    refine ⟨2 * β₀, fun β hβ => ?_⟩
    have hb : 0 < β := by linarith
    filter_upwards [h β (by linarith), h ((1 + t) * β) (by nlinarith), h ((1 - t) * β) (by nlinarith), hN, hE]
      with k h0 h1 h2 hNk hEk
    have hN' : (0 : ℝ) < N k := by exact_mod_cast hNk
    have hL := hΛ β k
    have h3 := (hEk _ hL).equip hNk hb ht ht1 (h0 _ hL) (h1 _ hL) (h2 _ hL)
    have e1 : 2 * t + 2 * t ^ 2 / t = 4 * t := by field_simp; ring
    rw [e1] at h3
    set E := mean β (Λ β k) (U k) (fun x => U k x - c k)
    have e : E / (N k * (1 / β)) - 1 = (β * E - N k) / N k := by field_simp
    rw [e, abs_div, abs_of_pos hN', div_le_iff₀ hN']
    exact h3.trans (mul_le_mul_of_nonneg_right hte hN'.le)

open Classical in
lemma bdr_mono (ℓ : ℝ) {r r' : ℝ} (h : r ≤ r') (S : Finset Site) : (bdr ℓ r S).card ≤ (bdr ℓ r' S).card :=
  Finset.card_le_card fun x hx => by
    obtain ⟨h7, p, hp, h8⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨h7, p, hp, h8.trans h⟩

lemma boundary_eq (ℓ r : ℝ) (S : Finset Site) : boundary ℓ r S = bdr ℓ r S := by
  unfold boundary bdr; congr

section
variable {m n ℓ : ℝ} (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) (hℓa : ℓ ≤ Gen.spacing m n)
include hn hm hℓ hℓa

theorem frozen_abs {η : ℝ} (hη : 0 < η) : ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∃ r C : ℝ, 0 ≤ C ∧
    ∀ S : Finset Site, S.Nonempty → ∀ Λ : Set Plane, FrozenBox ℓ S Λ →
      |LZ Λ (N := S.card) (frozenEnergy m n ℓ S) (crystalEnergy m n ℓ S) β + S.card * Real.log β +
        S.card * harmConst m n ℓ| ≤ η * S.card + C * (bdr ℓ r S).card := by
  obtain ⟨b₁, hb₁, h1⟩ := frozen_LZ_le hn hm hℓ hℓa hη
  obtain ⟨r₂, C₂, b₂, hC₂, -, hb₂, h2⟩ := le_frozen_LZ hn hm hℓ hℓa hη
  have hmax : 1 ≤ max b₁ b₂ := hb₁.trans (le_max_left _ _)
  refine ⟨max b₁ b₂ ^ 60, by positivity, fun β hβ => ?_⟩
  obtain ⟨b, hb, rfl, hlog⟩ := exists_b60 hmax hβ
  obtain ⟨r₁, C₁, hC₁, h3⟩ := h1 b ((le_max_left _ _).trans hb)
  refine ⟨max r₁ r₂, max C₁ C₂, hC₁.trans (le_max_left _ _), fun S hS Λ hΛ => ?_⟩
  have h4 := h3 S hS Λ hΛ
  have h5 := h2 b ((le_max_right _ _).trans hb) S hS Λ hΛ
  have e : harmConst m n ℓ = thL m n ℓ := by rw [harmConst_eq hn hm hℓ]; unfold thL; ring
  have g1 : C₁ * (bdr ℓ r₁ S).card ≤ max C₁ C₂ * (bdr ℓ (max r₁ r₂) S).card :=
    mul_le_mul (le_max_left _ _) (by exact_mod_cast bdr_mono ℓ (le_max_left _ _) S) (Nat.cast_nonneg _)
      (hC₁.trans (le_max_left _ _))
  have g2 : C₂ * (bdr ℓ r₂ S).card ≤ max C₁ C₂ * (bdr ℓ (max r₁ r₂) S).card :=
    mul_le_mul (le_max_right _ _) (by exact_mod_cast bdr_mono ℓ (le_max_right _ _) S) (Nat.cast_nonneg _)
      (hC₁.trans (le_max_left _ _))
  rw [hlog] at h4 h5
  rw [e, abs_le]
  have h6 : LZ Λ (N := S.card) (frozenEnergy m n ℓ S) (crystalEnergy m n ℓ S) (b ^ 60) =
    LZ Λ (N := S.card) (HB m n ℓ S) (HB m n ℓ S (sites ℓ S)) (b ^ 60) := rfl
  rw [h6]
  constructor <;> linarith

end

/-- The lemma on the harmonic constant. -/
theorem harmonicConstant : HarmonicConstant := fun _ _ _ hn hm hℓ hℓa => harmonic_constant hn hm hℓ hℓa

/-- **Theorem 1.1 (a).** -/
theorem frozenFreeEnergy : FrozenFreeEnergy := fun m n ℓ hn hm hℓ hℓa η hη => by
  obtain ⟨β₀, hβ₀, h⟩ := frozen_abs hn hm hℓ hℓa hη
  refine ⟨β₀, hβ₀, fun β hβ => ?_⟩
  obtain ⟨r, C, hC, h1⟩ := h β hβ
  refine ⟨r, C, fun S hS Λ hΛ => ?_⟩
  have h2 := h1 S hS Λ hΛ
  have h3 := beta_free (hβ₀.trans_le hβ).ne' Λ (N := S.card) (frozenEnergy m n ℓ S) (crystalEnergy m n ℓ S)
  rw [h3, boundary_eq, ← abs_neg]
  refine le_trans (le_of_eq ?_) h2
  congr 1; ring

/-- **Theorem 1.1 (b).** -/
theorem frozenEquipartition : FrozenEquipartition := fun m n ℓ hn hm hℓ hℓa S hS Λ hΛ => by
  have hN : ∀ᶠ k in atTop, 0 < (S k).card := hS.1.eventually_gt_atTop 0
  refine asymp (N := fun k => (S k).card) (Λ := Λ) (U := fun k => frozenEnergy m n ℓ (S k))
    (c := fun k => crystalEnergy m n ℓ (S k)) (θ := harmConst m n ℓ) (L := fun k => {A | FrozenBox ℓ (S k) A}) hΛ hN ?_ ?_
  · filter_upwards [hN] with k hk A hA
    exact frozen_ens hn hm hℓ (S k) hℓa (Finset.card_pos.mp hk) hA
  · intro η hη
    obtain ⟨β₀, hβ₀, h⟩ := frozen_abs hn hm hℓ hℓa (half_pos hη)
    refine ⟨β₀, hβ₀, fun β hβ => ?_⟩
    obtain ⟨r, C, hC, h1⟩ := h β hβ
    filter_upwards [hN, (hS.2 r).eventually (gt_mem_nhds (show 0 < η / (2 * (C + 1)) by positivity))] with k hk hk2 A hA
    have hN' : (0 : ℝ) < (S k).card := by exact_mod_cast hk
    refine (h1 (S k) (Finset.card_pos.mp hk) A hA).trans ?_
    rw [boundary_eq, div_lt_iff₀ hN'] at hk2
    have h3 := mul_le_mul_of_nonneg_left hk2.le hC
    have h4 : C * (η / (2 * (C + 1)) * (S k).card) ≤ η / 2 * (S k).card := by
      have h5 : C * (η / (2 * (C + 1))) ≤ η / 2 := by
        have e : C * (η / (2 * (C + 1))) = η / 2 * (C / (C + 1)) := by field_simp
        rw [e]
        have h6 : C / (C + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        nlinarith
      calc _ = C * (η / (2 * (C + 1))) * (S k).card := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h5 hN'.le
    linarith

end LJ.Low