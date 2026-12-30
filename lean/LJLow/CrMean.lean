import LJLow.CrRowSum

/-! # The finite-volume mean-energy bound in Section 11.3 -/

open MeasureTheory Set Filter Topology
namespace LJ.Low
open LJ LowStatement

lemma boundary_mono (ℓ : ℝ) {r t : ℝ} (h : r ≤ t) (S : Finset Site) :
    ((boundary ℓ r S).card : ℝ) ≤ (boundary ℓ t S).card := by
  rw [boundary_eq, boundary_eq]
  exact_mod_cast bdr_mono ℓ h S

noncomputable def meanExcess (m n ℓ β : ℝ) (S : Finset Site) : ℝ :=
  mean β (voronoiUnion ℓ S) (N := S.card) (frozenEnergy m n ℓ S)
    (fun x => frozenEnergy m n ℓ S x - crystalEnergy m n ℓ S)

/-- Uniform over every finite shape, retaining the boundary term through the
convexity comparison at the three inverse temperatures. -/
theorem frozen_mean_boundary {m n ℓ : ℝ} (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ)
    (ha : ℓ ≤ Gen.spacing m n) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ β : ℝ in atTop, ∃ r C : ℝ, 0 ≤ C ∧ ∀ S : Finset Site, S.Nonempty →
      |β * meanExcess m n ℓ β S - S.card| ≤ η * S.card + C * (boundary ℓ r S).card := by
  let t := min (1/2) (η/4)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1/2 := min_le_left _ _
  have ht2 : 4 * t ≤ η := by linarith [show t ≤ η/4 from min_le_right _ _]
  obtain ⟨β₀, hb, h⟩ := frozen_abs hn hm hl ha (show 0 < t ^ 2 by positivity)
  filter_upwards [eventually_ge_atTop (2 * β₀)] with β hβ
  have hb' : 0 < β := by linarith
  obtain ⟨r₀, C₀, hc₀, h₀⟩ := h β (by linarith)
  obtain ⟨r₁, C₁, hc₁, h₁⟩ := h ((1+t)*β) (by nlinarith)
  obtain ⟨r₂, C₂, hc₂, h₂⟩ := h ((1-t)*β) (by nlinarith)
  let r := max r₀ (max r₁ r₂)
  let C := C₀ + C₁ + C₂
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨r,2*C/t,by positivity,fun S hS => ?_⟩
  have hN : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  let b := ((boundary ℓ r S).card : ℝ)
  have hbound : ∀ s K : ℝ, s ≤ r → 0 ≤ K → K ≤ C →
      t ^ 2 * S.card + K * (bdr ℓ s S).card ≤ (t ^ 2 + C * b / S.card) * S.card := by
    intro s K hs hk hk'
    rw [add_mul,div_mul_cancel₀ _ hN.ne',← boundary_eq]
    exact add_le_add_right (mul_le_mul hk' (boundary_mono ℓ hs S) (by positivity) hC) _
  have H := (frozenLaw hn hm hl ha hb' hS).ens.equip hS.card_pos hb' ht ht1
    ((h₀ S hS _ (frozenBox_voronoi hl S)).trans (hbound r₀ C₀ (le_max_left _ _) hc₀ (by unfold C; linarith)))
    ((h₁ S hS _ (frozenBox_voronoi hl S)).trans (hbound r₁ C₁
      ((le_max_left _ _).trans (le_max_right _ _)) hc₁ (by unfold C; linarith)))
    ((h₂ S hS _ (frozenBox_voronoi hl S)).trans (hbound r₂ C₂
      ((le_max_right _ _).trans (le_max_right _ _)) hc₂ (by unfold C; linarith)))
  have he : (2*t + 2 * (t^2 + C*b/S.card) / t) * S.card = 4*t*S.card + 2*C/t*b := by
    field_simp
    ring
  rw [he] at H
  exact H.trans (add_le_add_left (mul_le_mul_of_nonneg_right ht2 hN.le) _)

/-- A fixed multiple of mean excess can be made arbitrarily small per site. -/
lemma absorb_mean {m n ℓ : ℝ} (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ)
    (ha : ℓ ≤ Gen.spacing m n) {A ε : ℝ} (ha' : 0 ≤ A) (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∃ r C : ℝ, 0 ≤ C ∧ ∀ S : Finset Site, S.Nonempty →
      A * meanExcess m n ℓ β S ≤ ε * S.card + C * (boundary ℓ r S).card := by
  filter_upwards [frozen_mean_boundary hn hm hl ha one_pos, eventually_gt_atTop 0,
    eventually_ge_atTop (2*A/ε)] with β h hb hβ
  obtain ⟨r,C,hc,H⟩ := h
  refine ⟨r,A*C/β, by positivity, fun S hS => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (H S hS)).2 ha'
  rw [div_le_iff₀ hε] at hβ
  have h2 := mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)
  refine le_of_mul_le_mul_left ?_ hb
  rw [mul_add, ← mul_assoc β (A*C/β),mul_div_cancel₀ _ hb.ne']
  linarith only [h1,h2]

end LJ.Low
