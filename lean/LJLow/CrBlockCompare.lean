import LJLow.CrRegionSum
import LJLow.CrHessianBound

/-! # Lemma 11.6. From the interior comparison to the pointwise estimate

The local harmonic estimate is an explicit hypothesis here. It concerns
the restrictions to well-separated good interiors and has no expectations.
-/

open MeasureTheory Set Filter Topology
namespace LJ.Low.Index
open LJ LowStatement SPair
variable {m n ℓ τ : ℝ} {B : Finset Site} {R : ℕ} {G : ℕ → Ker}

/-- The remaining single-square estimates, summed to allow for the tail
and crowding errors. Only the coefficient of the bulk energy is sharp.
The error coefficient must be chosen before the index i. -/
def InteriorComparison (P : SPair m n ℓ) (G : ℕ → Ker) (B : Finset Site) (R : ℕ) (τ : ℝ)
    (θ₀ θ₁ : ℝ → ℝ) (Cψ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, j < i → ∀ᶠ β : ℝ in atTop,
    ∀ S : Finset Site, S.Nonempty → ∀ ψ, WallCut ℓ Cψ S ψ →
    ∀ x ∈ confs (voronoiUnion ℓ S) S.card, Function.Injective (atTag (S := S) ℓ x) →
    ∀ Q, Boxes ℓ β S Q →
      let M := side ℓ β
      let ρ := layer β
      let T := good P (G i) Q M ρ (budget ℓ β M) x
      let Y := frY ℓ S x
      let u := crField θ₀ θ₁ ψ B ℓ τ R S x
      β * (∑ q ∈ T, frozenPairHess m n ℓ S x (interiorMotion q M ρ x u)) ≤
        (1+ε) * β * (∑ q ∈ T, energy P (G j) Y (Sq q M)) +
        C * β * (∑ q ∈ T, energy P (G j) Y (ringRegion q M ρ)) +
        C * β * exterior P (G i) Q β S x + ε * (β * P.dB S x + S.card)

private lemma collect_blocks {ε β A C H h δ e a b N : ℝ}
    (he : 0 < ε) (hb : 0 < β) (hc : 0 ≤ C) (hd : 0 ≤ δ)
    (hc' : C ≤ ε * β ^ 4) (ha : a ≤ 2 * δ) (hb' : b ≤ 32 * e + (β ^ 4)⁻¹ * δ)
    (hH : H ≤ h + ε * δ + A * e)
    (hh : β*h ≤ (1+ε)*β*a + C*β*b + C*β*e + ε*(β*δ + N)) :
    β * H ≤ (2+5*ε) * (β*δ) + ε*N + (A+33*C) * (β*e) := by
  have h1 : C * (β ^ 4)⁻¹ ≤ ε := by rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; exact hc'
  linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ (1+ε)*β by positivity),
    mul_le_mul_of_nonneg_left hb' (mul_nonneg hc hb.le), mul_le_mul_of_nonneg_left hH hb.le,hh,
    mul_le_mul_of_nonneg_right h1 (mul_nonneg hb.le hd)]

theorem pointwise_of_interiors (P : SPair m n ℓ) (H : P.K.RootSequence G)
    (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) (hR : 1 ≤ R) (hB : B.Nonempty)
    (hr : ∀ v ∈ B, rot60 v ∈ B) (hs : ∀ v, fieldKer B v ≠ 0 → hexLen v ≤ R - 1)
    (ht : 0 < τ) (ht' : τ ≤ 1/100) {θ₀ θ₁ : ℝ → ℝ} (hθ : Cutoffs θ₀ θ₁)
    {Cψ : ℝ} (hlocal : InteriorComparison P G B R τ θ₀ θ₁ Cψ) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i : ℕ in atTop, ∀ᶠ β : ℝ in atTop,
    ∀ S : Finset Site, S.Nonempty → ∀ ψ, WallCut ℓ Cψ S ψ →
    ∀ x ∈ confs (voronoiUnion ℓ S) S.card, Function.Injective (atTag (S := S) ℓ x) →
    ∀ Q, Boxes ℓ β S Q →
      β * fieldHess (frozenEnergy m n ℓ S) (crField θ₀ θ₁ ψ B ℓ τ R S) x ≤
        (2 + 5*ε) * (β * P.dB S x) + ε*S.card + K * (β * exterior P (G i) Q β S x) := by
  obtain ⟨j,C,hC,h⟩ := hlocal ε he
  obtain ⟨A,d,hA,hd,h'⟩ := hessian_squares P hn hm hl hR hB hr hs he
  refine ⟨A+33*C,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop j] with i hi
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_ge_atTop (C/ε),h i hi,
    index_comparison P hn hm hl H hi,layer_large.eventually (eventually_ge_atTop d),
    scale_separation P hl] with β hb hc hv hidx hρ hsep
  intro S hS ψ hw x hx hin Q hQ
  let M := side ℓ β
  let ρ := layer β
  let T := good P (G i) Q M ρ (budget ℓ β M) x
  have hh := hv S hS ψ hw x hx hin Q hQ
  have hsub : T ⊆ Q := Finset.filter_subset _ _
  have hdis : (T : Set Plane).PairwiseDisjoint fun q => Sq q M :=
    fun _ hp _ hq => hQ.disjoint (hsub hp) (hsub hq)
  have hsplit := h' τ ht ht' θ₀ θ₁ hθ Cψ S ψ hw x hx hin _ _ (H.minor i) T M ρ hρ hdis
    (hsep (G i) Q _ x (mobile_inj hin))
  have htot := (energy_total P hn hm hl hin (H.minor j)).2
  have hd' : 0 ≤ P.dB S x := by linarith [(energy_nonneg _ _ _ _).trans htot]
  have hmain := (energy_sum P hn hm hl (H.minor j) hin hdis (fun _ _ => subset_univ _)
    (fun q _ => measurableSet_Sq q M) MeasurableSet.univ).trans htot
  have hrng := (ring_sum P hn hm hl (H.minor j) hin (hd.trans_le hρ) hdis).trans
    (hidx T M S x hin)
  have hce : C ≤ ε * β^4 := by
    rw [div_le_iff₀ he] at hc
    rw [mul_comm β] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hb.le (by norm_num)) he.le)
  rw [exterior_eq P (G i) Q β x hin] at hh ⊢
  exact collect_blocks he (by linarith) hC hd' hce hmain hrng hsplit hh

end LJ.Low.Index
