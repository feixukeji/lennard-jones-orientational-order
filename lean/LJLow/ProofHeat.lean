import LJLow.HeatB
import LJLow.HeatF

/-!
# Theorem 1.6 (a), (b): the specific heat with frozen boundary conditions
-/

open MeasureTheory Set Filter Topology

namespace LJ.Low

open LJ LowStatement

section
variable {m n ℓ : ℝ} (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) (hℓa : ℓ ≤ Gen.spacing m n)
include hn hm hℓ hℓa

lemma frz_ens_ev {S : ℕ → Finset Site} (hS : Regular ℓ S) {Λ : ℕ → Set Plane} (hΛ : ∀ k, FrozenBox ℓ (S k) (Λ k)) :
    ∀ᶠ k in atTop, Ens (Λ k) (N := (S k).card) (frozenEnergy m n ℓ (S k)) (crystalEnergy m n ℓ (S k)) := by
  filter_upwards [hS.1.eventually_gt_atTop 0] with k hk
  exact frozen_ens hn hm hℓ (S k) hℓa (Finset.card_pos.mp hk) (hΛ k)

lemma frz_heat_ev {S : ℕ → Finset Site} (hS : Regular ℓ S) {η : ℝ} (hη : 0 < η) : ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∀ᶠ k in atTop,
    (1 - η) * (S k).card ≤ β ^ 2 * evar β (voronoiUnion ℓ (S k)) (N := (S k).card) (frozenEnergy m n ℓ (S k)) := by
  obtain ⟨β₀, hβ₀, h⟩ := frozen_heat hn hm hℓ hℓa (half_pos hη)
  refine ⟨β₀, hβ₀, fun β hβ => ?_⟩
  obtain ⟨r, C, hC, h1⟩ := h β hβ
  filter_upwards [hS.1.eventually_gt_atTop 0, (hS.2 r).eventually (gt_mem_nhds (show 0 < η / (2 * (C + 1)) by positivity))] with k hk hk2
  have hN' : (0 : ℝ) < (S k).card := by exact_mod_cast hk
  refine le_trans ?_ (h1 (S k) (Finset.card_pos.mp hk))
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

lemma frz_avg {S : ℕ → Finset Site} (hS : Regular ℓ S) {Λ : ℕ → Set Plane} (hΛ : ∀ k, FrozenBox ℓ (S k) (Λ k)) :
    HeatAverage Λ (N := fun k => (S k).card) (fun k => frozenEnergy m n ℓ (S k)) :=
  heat_avg (hS.1.eventually_gt_atTop 0) (frz_ens_ev hn hm hℓ hℓa hS hΛ)
    ((frozenEquipartition m n ℓ hn hm hℓ hℓa S hS (fun _ => Λ) fun _ => hΛ).2)

end

theorem frozenHeatAverage : FrozenHeatAverage := fun m n ℓ hn hm hℓ hℓa S hS Λ hΛ =>
  ⟨heat_deriv (frz_ens_ev hn hm hℓ hℓa hS hΛ), frz_avg hn hm hℓ hℓa hS hΛ⟩

/-- **Theorem 1.6 (a).** -/
theorem frozenHeatLower : FrozenHeatLower := fun m n ℓ hn hm hℓ hℓa => by
  refine ⟨fun η hη => ?_, fun S hS => ?_⟩
  · obtain ⟨β₀, hβ₀, h⟩ := frozen_heat hn hm hℓ hℓa hη
    refine ⟨β₀, hβ₀, fun β hβ => ?_⟩
    obtain ⟨r, C, -, h1⟩ := h β hβ
    refine ⟨r, C, fun S hS => ?_⟩
    rw [boundary_eq]; exact h1 S hS
  · exact heat_lower (hS.1.eventually_gt_atTop 0) (frz_ens_ev hn hm hℓ hℓa hS fun k => frozenBox_voronoi hℓ (S k))
      fun η hη => frz_heat_ev hn hm hℓ hℓa hS hη

/-- **Theorem 1.6 (b).** -/
theorem frozenHeatMean : FrozenHeatMean := fun m n ℓ hn hm hℓ hℓa S hS => by
  have hN : ∀ᶠ k in atTop, 0 < (S k).card := hS.1.eventually_gt_atTop 0
  have hE := frz_ens_ev hn hm hℓ hℓa hS fun k => frozenBox_voronoi hℓ (S k)
  have h := heat_mean hN hE (frz_avg hn hm hℓ hℓa hS fun k => frozenBox_voronoi hℓ (S k))
    ((frozenHeatLower m n ℓ hn hm hℓ hℓa).2 S hS)
  exact ⟨h, heat_measure hN hE h⟩

end LJ.Low