import LJLow.CrChoice
import LJLow.ProofHeat

/-!
# Section 11.6. The equivalence following Corollary 11.7

Both iterated upper limits are stated with eventual inequalities. The
reverse implication uses only the bounds for the chosen fields and the
independently proved lower bound for heat. The forward implication needs
the existence of fields as asserted by Corollary 11.7.
-/

open MeasureTheory Set Filter Topology

namespace LJ.LowStatement
open LJ

/-- Per-particle energy variance multiplied by β². -/
noncomputable def heatAt (m n ℓ β : ℝ) (S : Finset (ℤ × ℤ)) : ℝ :=
  β ^ 2 * variance β (voronoiUnion ℓ S) (N := S.card) (frozenEnergy m n ℓ S) / S.card

/-- The pointwise limit with size taken to infinity first. -/
def PointwiseHeat (m n ℓ : ℝ) (S : ℕ → Finset (ℤ × ℤ)) : Prop :=
  IterLim fun β k => heatAt m n ℓ β (S k) - 1

/-- The observable W in the corollary. -/
noncomputable def crW (m n ℓ β : ℝ) (B : Finset (ℤ × ℤ)) (R : ℕ) (τ : ℝ)
    (θ₀ θ₁ : ℝ → ℝ) (S : Finset (ℤ × ℤ)) (ψ : Plane → ℝ) (x : Fin S.card → Plane) : ℝ :=
  β * (frozenEnergy m n ℓ S x - crystalEnergy m n ℓ S) -
    1 / 2 * crA β (frozenEnergy m n ℓ S) (crField θ₀ θ₁ ψ B ℓ τ R S) x

noncomputable def crVariance (m n ℓ β : ℝ) (B : Finset (ℤ × ℤ)) (R : ℕ) (τ : ℝ)
    (θ₀ θ₁ : ℝ → ℝ) (S : Finset (ℤ × ℤ)) (ψ : Plane → ℝ) : ℝ :=
  varOf β (voronoiUnion ℓ S) (frozenEnergy m n ℓ S) (crW m n ℓ β B R τ θ₀ θ₁ S ψ)

/-- The two finite-volume inequalities, including existence of the second moment. -/
def CrBounds (m n ℓ η : ℝ) (B : Finset (ℤ × ℤ)) (R : ℕ) (τ : ℝ) (θ₀ θ₁ : ℝ → ℝ) : Prop :=
  ∀ Cψ : ℝ, ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∃ r C : ℝ, ∀ S : Finset (ℤ × ℤ), S.Nonempty →
    ∀ ψ, WallCut ℓ Cψ S ψ →
      let U : (Fin S.card → Plane) → ℝ := frozenEnergy m n ℓ S
      let W := crW m n ℓ β B R τ θ₀ θ₁ S ψ
      IntegrableOn (fun x => W x ^ 2 * Real.exp (-β * U x)) (confs (voronoiUnion ℓ S) S.card) ∧
      varOf β (voronoiUnion ℓ S) U W ≤
        β ^ 2 * variance β (voronoiUnion ℓ S) U - (1 - η) * S.card + C * (boundary ℓ r S).card ∧
      β * √(variance β (voronoiUnion ℓ S) U) ≤
        √(varOf β (voronoiUnion ℓ S) U W) + √((1 + η) * S.card + C * (boundary ℓ r S).card)

/-- The right side of the equivalence, including (11.18). The field is
chosen before the error in the two limsups. -/
def SmallRemainder (m n ℓ : ℝ) (S : ℕ → Finset (ℤ × ℤ)) (θ₀ θ₁ : ℝ → ℝ)
    (ψ : ℕ → Plane → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (B : Finset (ℤ × ℤ)) (R : ℕ) (τ : ℝ), B.Nonempty ∧
    (∀ v ∈ B, rot60 v ∈ B) ∧ 2 ≤ R ∧ (∀ v, fieldKer B v ≠ 0 → hexLen v ≤ R - 1) ∧ 0 < τ ∧
    (∀ Y x Φ, IsPattern ℓ τ R Y x Φ → patField θ₀ θ₁ B ℓ τ R Y x = patVal θ₀ θ₁ B ℓ τ R Y Φ) ∧
    CrBounds m n ℓ η B R τ θ₀ θ₁ ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ β : ℝ in atTop, ∀ᶠ k : ℕ in atTop,
      crVariance m n ℓ β B R τ θ₀ θ₁ (S k) (ψ k) / (S k).card ≤ η + ε

end LJ.LowStatement

namespace LJ.Low
open LJ LowStatement

lemma fieldKer_radius (B : Finset Site) : ∃ R : ℕ, 2 ≤ R ∧ ∀ v, fieldKer B v ≠ 0 → hexLen v ≤ R - 1 := by
  unfold fieldKer
  generalize (40 : ℕ) = j
  let f := ((1 - meanSq B) ^ j).coeff
  obtain ⟨d, hd⟩ := (f.support.finite_toSet.image hexLen).bddAbove
  refine ⟨d.toNat + 2, by omega, fun v hv => ?_⟩
  have hs : v ∈ f.support := Finsupp.mem_support_iff.mpr hv
  have h : hexLen v ≤ d := hd ⟨v, hs, rfl⟩
  omega

lemma heatAt_eq (m n ℓ β : ℝ) (S : Finset Site) :
    heatAt m n ℓ β S = specHeat (1 / β) (voronoiUnion ℓ S) (N := S.card) (frozenEnergy m n ℓ S) := by
  simp [heatAt, specHeat]

variable {m n ℓ : ℝ} {S : ℕ → Finset Site} {θ₀ θ₁ : ℝ → ℝ} {Cψ : ℝ} {ψ : ℕ → Plane → ℝ}

lemma negligible_boundary (hS : Regular ℓ S) (C r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, C * (boundary ℓ r (S k)).card ≤ ε * (S k).card := by
  have ht := (hS.2 r).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε), hS.1.eventually_gt_atTop 0] with k hk hk0
  have hn : (0 : ℝ) < (S k).card := by exact_mod_cast hk0
  rw [← mul_div_assoc, div_lt_iff₀ hn] at hk
  exact hk.le

theorem smallRemainder_of_pointwise (hc : Criterion) (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ)
    (ha : ℓ ≤ Gen.spacing m n) (hS : Regular ℓ S) (hθ : Cutoffs θ₀ θ₁)
    (hψ : ∀ k, WallCut ℓ Cψ (S k) (ψ k)) (hp : PointwiseHeat m n ℓ S) :
    SmallRemainder m n ℓ S θ₀ θ₁ ψ := by
  intro η hη
  obtain ⟨B, hB, hrot, h⟩ := hc m n ℓ hn hm hℓ ha η hη
  obtain ⟨R, hR, hk⟩ := fieldKer_radius B
  obtain ⟨τ, ht, hτ⟩ := h R hR hk
  obtain ⟨hval, hbounds⟩ := hτ τ ht le_rfl θ₀ θ₁ hθ
  refine ⟨B, R, τ, hB, hrot, hR, hk, ht, hval, hbounds, fun ε hε => ?_⟩
  obtain ⟨β₀, _, h0⟩ := hbounds Cψ
  obtain ⟨β₁, h1⟩ := hp _ (half_pos hε)
  filter_upwards [eventually_ge_atTop β₀, eventually_ge_atTop β₁] with β hb hb'
  obtain ⟨r, C, hu⟩ := h0 β hb
  filter_upwards [h1 β hb', negligible_boundary hS C r (half_pos hε), hS.1.eventually_gt_atTop 0] with k h2 h3 hn0
  have hn' : (0 : ℝ) < (S k).card := by exact_mod_cast hn0
  have h4 := (hu (S k) (Finset.card_pos.mp hn0) _ (hψ k)).2.1
  have h5 := (abs_le.mp h2).2
  rw [heatAt, sub_le_iff_le_add, div_le_iff₀ hn'] at h5
  rw [div_le_iff₀ hn']
  unfold crVariance crW
  linarith only [h3, h4, h5]

private lemma cr_sqrt_bound {N v w e β η : ℝ} (hN : 0 < N) (hβ : 0 ≤ β)
    (hw : w / N ≤ η + η) (he : e ≤ η * N)
    (h : β * √v ≤ √w + √((1 + η) * N + e)) :
    β ^ 2 * v / N ≤ (√(η + η) + √(1 + η + η)) ^ 2 := by
  have h1 := Real.sqrt_le_sqrt ((div_le_iff₀ hN).mp hw)
  have h2 := Real.sqrt_le_sqrt (show (1 + η) * N + e ≤ (1 + η + η) * N by linarith)
  rw [Real.sqrt_mul' _ hN.le] at h1 h2
  have h3 := pow_le_pow_left₀ (by positivity) (h.trans (add_le_add h1 h2)) 2
  rw [← add_mul, mul_pow, mul_pow, Real.sq_sqrt hN.le] at h3
  have hv : v ≤ √v ^ 2 := by
    rcases le_total v 0 with hv | hv
    · exact hv.trans (sq_nonneg _)
    · exact (Real.sq_sqrt hv).ge
  exact (div_le_iff₀ hN).mpr ((mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans h3)

/-- This direction does not assume Corollary 11.7. -/
theorem pointwise_of_smallRemainder (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ)
    (ha : ℓ ≤ Gen.spacing m n) (hS : Regular ℓ S) (hψ : ∀ k, WallCut ℓ Cψ (S k) (ψ k))
    (hw : SmallRemainder m n ℓ S θ₀ θ₁ ψ) : PointwiseHeat m n ℓ S := by
  intro ε hε
  have ht : Continuous fun η : ℝ => (√(η + η) + √(1 + η + η)) ^ 2 := by fun_prop
  obtain ⟨η, hη, hu⟩ : ∃ η : ℝ, 0 < η ∧ (√(η + η) + √(1 + η + η)) ^ 2 < 1 + ε := by
    have he := ((ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually
      (gt_mem_nhds (show (√((0 : ℝ) + 0) + √(1 + 0 + 0)) ^ 2 < 1 + ε by simpa))
    exact ((show ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η from self_mem_nhdsWithin).and he).exists
  obtain ⟨B, R, τ, _, _, _, _, _, _, hbound, hlim⟩ := hw η hη
  obtain ⟨β₀, hβ₀, h0⟩ := hbound Cψ
  obtain ⟨β₁, _, h1⟩ := frz_heat_ev hn hm hℓ ha hS hε
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_ge_atTop β₀, eventually_ge_atTop β₁, hlim η hη] with β hb hb' hw'
  obtain ⟨r, C, hu'⟩ := h0 β hb
  filter_upwards [h1 β hb', negligible_boundary hS C r hη, hw', hS.1.eventually_gt_atTop 0] with k hl he hwk hk
  have hN : (0 : ℝ) < (S k).card := by exact_mod_cast hk
  have hi := (hu' (S k) (Finset.card_pos.mp hk) _ (hψ k)).2.2
  have hh : heatAt m n ℓ β (S k) < 1 + ε :=
    (cr_sqrt_bound hN (hβ₀.le.trans hb) hwk he hi).trans_lt hu
  have hlo : 1 - ε ≤ heatAt m n ℓ β (S k) := (le_div_iff₀ hN).mpr hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem heatCriterionIff (hc : Criterion) (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ)
    (ha : ℓ ≤ Gen.spacing m n) (hS : Regular ℓ S) (hθ : Cutoffs θ₀ θ₁)
    (hψ : ∀ k, WallCut ℓ Cψ (S k) (ψ k)) :
    PointwiseHeat m n ℓ S ↔ SmallRemainder m n ℓ S θ₀ θ₁ ψ :=
  ⟨smallRemainder_of_pointwise hc hn hm hℓ ha hS hθ hψ, pointwise_of_smallRemainder hn hm hℓ ha hS hψ⟩

end LJ.Low
