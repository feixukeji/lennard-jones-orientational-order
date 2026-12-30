import LJLow.CrSchur
import LJLow.CrComparison

/-!
# Uniform control of the mean Hessian by energy excess

This bound is uniform in the volume and in the cutoff tolerance.
Its coefficient comes from absolute summation. Corollary 11.7 needs
the sharper coefficient 2 + ε from the harmonic comparison.
-/

open MeasureTheory Set Filter Topology
namespace LJ.Low
open LJ LowStatement

variable {R N : ℕ} {B S : Finset Site} {m n ℓ τ β : ℝ}

theorem fieldHess_excess (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) (ha : ℓ ≤ Gen.spacing m n)
    (hR : 1 ≤ R) (hB : B.Nonempty) (hr : ∀ v ∈ B, rot60 v ∈ B)
    (hs : ∀ v, fieldKer B v ≠ 0 → hexLen v ≤ R - 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ, 0 < τ → τ ≤ 1/100 →
      ∀ θ₀ θ₁, Cutoffs θ₀ θ₁ → ∀ (Cψ : ℝ) (S : Finset Site), S.Nonempty → ∀ ψ, WallCut ℓ Cψ S ψ →
      ∀ x ∈ confs (voronoiUnion ℓ S) S.card, Function.Injective (atTag (S := S) ℓ x) →
      |fieldHess (frozenEnergy m n ℓ S) (crField θ₀ θ₁ ψ B ℓ τ R S) x| ≤
        C * (frozenEnergy m n ℓ S x - crystalEnergy m n ℓ S) := by
  obtain ⟨P,c₀,hc,hP⟩ := frz_hyp hn hm hl ha
  obtain ⟨A,hA,hsu⟩ := hessian_schur hn hm hl
  obtain ⟨K,hK,hk⟩ := field_length P hn hm hl hR hB hr hs
  obtain ⟨D,hD,hd⟩ := crField_bound hR hB hr hs
  refine ⟨A * (K + (D * (1/100) * ℓ) ^ 2 * c₀⁻¹), by positivity, ?_⟩
  intro τ ht ht' θ₀ θ₁ hθ Cψ S hS ψ hw x hx hi
  let ξ : Mob S.card → Mob S.card := crField θ₀ θ₁ ψ B ℓ τ R S
  have hu : ∀ i, ‖ξ x i‖ ≤ D * (1 / 100) * ℓ := fun i =>
    (hd _ _ hl ht ht' _ _ hθ _ _ _ hw _ x i).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht' hD) hl.le)
  unfold fieldHess
  rw [frozenHess_pairs hn hm hl hx (mobile_inj hi)]
  refine (hsu S _ x (ξ x) _ hx hi (isolated_field (mobile_inj hi)) hu).trans ?_
  rw [mul_assoc A,add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add (hk _ ht ht' _ _ hθ _ _ _ hw _ hi) ?_) hA
  rw [mul_assoc _ c₀⁻¹]
  exact mul_le_mul_of_nonneg_left (offHex_bound (hP S hS) hc hx hi) (sq_nonneg _)

namespace FrozenLaw
variable {ξ F : Mob N → Mob N} (E : FrozenLaw m n ℓ β S N)
include E
local notation "U" => (frozenEnergy m n ℓ S (ι := Fin N))
local notation "H" => (softEnergy m n ℓ S (N := N))
local notation "D" => (confs (voronoiUnion ℓ S) N)
local notation "avg" => (mean β (voronoiUnion ℓ S) U)

lemma smoothHess_ae (hF : SmoothField ℓ S F) (he : ∀ x ∈ distinctTags ℓ S N, ξ =ᶠ[𝓝 x] F) :
    fieldHess U ξ =ᵐ[volume.restrict D] fieldHess H F := by
  filter_upwards [ae_restrict_mem E.ens.measBox,ae_restrict_of_ae ae_injective] with x hx hi
  refine Eq.trans ?_ (E.hessian_eq hF hx hi)
  unfold fieldHess
  rw [(he x (elim_injective E.hl S hi hx)).eq_of_nhds]

lemma hessian_integrable (hF : SmoothField ℓ S F) (he : ∀ x ∈ distinctTags ℓ S N, ξ =ᶠ[𝓝 x] F) :
    IntegrableOn (fun x => fieldHess U ξ x * Real.exp (-β * U x)) D := by
  refine (E.weight_int (fieldHess_continuous E.smooth hF.smooth)).congr ?_
  filter_upwards [E.smoothHess_ae hF he] with x hx
  rw [hx]

lemma hessian_avg_le (hF : SmoothField ℓ S F) (he : ∀ x ∈ distinctTags ℓ S N, ξ =ᶠ[𝓝 x] F)
    {A B : ℝ} (h : ∀ x ∈ D, Function.Injective (atTag (S := S) ℓ x) →
        fieldHess U ξ x ≤ A + B * (U x - crystalEnergy m n ℓ S)) :
    avg (fieldHess U ξ) ≤ A + B * avg (fun x => U x - crystalEnergy m n ℓ S) := by
  rw [E.avg_congr (E.smoothHess_ae hF he)]
  refine E.avg_le_affine (fieldHess_continuous E.smooth hF.smooth) fun x hx hi => ?_
  have h1 := h x hx hi
  have h2 : fieldHess U ξ x = fieldHess U F x := by unfold fieldHess; rw [(he x hi).eq_of_nhds]
  rwa [h2, E.hessian_eq hF hx (mobile_inj hi)] at h1

end FrozenLaw

/-- A volume-uniform estimate with a finite coefficient depending on the kernel. -/
theorem hessian_volume_bound (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) (ha : ℓ ≤ Gen.spacing m n)
    (hR : 1 ≤ R) (hB : B.Nonempty) (hr : ∀ v ∈ B, rot60 v ∈ B)
    (hs : ∀ v, fieldKer B v ≠ 0 → hexLen v ≤ R - 1) :
    ∃ τ₀ A : ℝ, 0 < τ₀ ∧ 0 ≤ A ∧ ∀ᶠ β : ℝ in atTop,
      ∃ r C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ θ₀ θ₁, Cutoffs θ₀ θ₁ →
      ∀ (Cψ : ℝ) (S : Finset Site), S.Nonempty → ∀ ψ, WallCut ℓ Cψ S ψ →
        let U : Mob S.card → ℝ := frozenEnergy m n ℓ S
        let ξ : Mob S.card → Mob S.card := crField θ₀ θ₁ ψ B ℓ τ R S
        β * mean β (voronoiUnion ℓ S) U (fieldHess U ξ) ≤
          A * S.card + C * (boundary ℓ r S).card := by
  obtain ⟨t, ht, hc⟩ := patternChoice hR
  obtain ⟨A,hA,h⟩ := fieldHess_excess hn hm hl ha hR hB hr hs
  refine ⟨min t (1/100),2*A,lt_min ht (by norm_num),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0, frozen_mean_boundary hn hm hl ha one_pos] with β hb hu
  obtain ⟨r,C,hC,h0⟩ := hu
  refine ⟨r,A*C,by positivity,?_⟩
  intro τ hτ hτ' θ₀ θ₁ hθ Cψ S hS ψ hw
  obtain ⟨h1,h2⟩ := le_min_iff.mp hτ'
  obtain ⟨F,hF,he⟩ := smooth_extension hl hτ h2 hθ hw (hc _ _ hl hτ h1 _ hr _ _) S.card
  have E := frozenLaw hn hm hl ha hb hS
  have ha' := E.hessian_avg_le hF he (A := 0) (B := A) (by
    intro x hx hi
    rw [zero_add]; exact (le_abs_self _).trans (h _ hτ h2 _ _ hθ _ _ hS _ hw x hx hi))
  have he' := mul_le_mul_of_nonneg_left (abs_le.mp (h0 S hS)).2 hA
  unfold meanExcess at he'
  dsimp only
  linarith only [he',mul_le_mul_of_nonneg_left ha' hb.le]

end LJ.Low
