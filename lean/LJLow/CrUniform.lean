import LJLow.CrMean

/-! # Volume-uniform estimates for divergence and the trace term in Section 11 -/

open MeasureTheory Set Filter Topology
namespace LJ.Low
open LJ LowStatement

variable {N R : ℕ} {m n ℓ β τ Cψ : ℝ} {S B : Finset Site} {θ₀ θ₁ : ℝ → ℝ} {ψ : Plane → ℝ}

namespace FrozenLaw
variable (E : FrozenLaw m n ℓ β S N)
include E

local notation "U" => (frozenEnergy m n ℓ S (ι := Fin N))
local notation "D" => (confs (voronoiUnion ℓ S) N)
local notation "w" => (fun x : Mob N => Real.exp (-β * U x))
local notation "avg" => (mean β (voronoiUnion ℓ S) U)

lemma avg_le_affine {f : Mob N → ℝ} (hf : Continuous f) {a b : ℝ}
    (h : ∀ x ∈ D, Function.Injective (atTag (S := S) ℓ x) →
      f x ≤ a + b * (U x - crystalEnergy m n ℓ S)) :
    avg f ≤ a + b * avg (fun x => U x - crystalEnergy m n ℓ S) := by
  have ht := E.ens.integrable_exp E.hb.le
  have h1 : IntegrableOn (fun x => (U x - crystalEnergy m n ℓ S) * w x) D :=
    by simpa only [pow_one] using E.ens.integrable_pow E.hb 1
  have h2 := integral_mono_ae (E.weight_int hf) ((ht.const_mul a).add (h1.const_mul b)) (by
    filter_upwards [ae_restrict_mem E.ens.measBox,ae_restrict_of_ae (ae_tags E.hl S N)] with x hx hi
    have he := mul_le_mul_of_nonneg_right (h x hx hi) (Real.exp_pos (-β * U x)).le
    simpa only [add_mul, mul_assoc, Pi.add_apply] using he)
  simp only [Pi.add_apply] at h2
  rw [integral_add (ht.const_mul _) (h1.const_mul _), integral_const_mul, integral_const_mul] at h2
  unfold mean
  have hp := E.ens.integral_pos E.hb.le
  refine (div_le_div_of_nonneg_right h2 hp.le).trans_eq ?_
  rw [add_div, mul_div_cancel_right₀ _ hp.ne', mul_div_assoc]

lemma trace_estimates {F ξ : Mob N → Mob N} (hF : SmoothField ℓ S F)
    (he : ∀ x ∈ distinctTags ℓ S N, ξ =ᶠ[𝓝 x] F) {a b d : ℝ}
    (h : ∀ x ∈ D, Function.Injective (atTag (S := S) ℓ x) →
      d - (a + b * (U x - crystalEnergy m n ℓ S)) ≤ divg ξ x ∧
      traceSq ξ x ≤ 2 * N + (a + b * (U x - crystalEnergy m n ℓ S))) :
    let err := a + b * avg (fun x => U x - crystalEnergy m n ℓ S)
    d - err ≤ avg (divg ξ) ∧ avg (traceSq ξ) ≤ 2 * N + err := by
  have h1 : avg (divg ξ) = avg (divg F) := by
    apply E.avg_congr
    filter_upwards [ae_restrict_of_ae (ae_tags E.hl S N)] with x hx
    unfold divg; rw [(he x hx).fderiv_eq]
  have h2 : avg (traceSq ξ) = avg (traceSq F) := by
    apply E.avg_congr
    filter_upwards [ae_restrict_of_ae (ae_tags E.hl S N)] with x hx
    unfold traceSq; rw [(he x hx).fderiv_eq]
  dsimp only
  rw [h1,h2]
  constructor
  · have hc := (divg_smooth hF.smooth).continuous
    have h3 := E.avg_le_affine (hc.const_mul (-1)) (a := a - d) (b := b) (by
      intro x hx hi
      have hu := (h x hx hi).1
      unfold divg at hu ⊢
      rw [(he x hi).fderiv_eq] at hu
      linarith)
    rw [E.avg_scale] at h3
    linarith
  · rw [← add_assoc]
    refine E.avg_le_affine (traceSq_continuous hF.smooth) fun x hx hi => ?_
    have hu := (h x hx hi).2
    unfold traceSq at hu ⊢
    rw [(he x hi).fderiv_eq, ← add_assoc] at hu
    exact hu

end FrozenLaw

/-- These bounds hold for every sufficiently small fixed tolerance.
The number of particles and the particular wall cutoff are chosen last. -/
theorem uniform_traces (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) (ha : ℓ ≤ Gen.spacing m n)
    (ht : 0 < τ) (ht' : τ ≤ 1/100) (hR : 1 ≤ R)
    (hmass : ∑ v ∈ patSet R, fieldKer B v = 0) (hk : ∑ v ∈ patSet R, fieldKer B v ^ 2 ≤ 1)
    (hθ : Cutoffs θ₀ θ₁)
    (hc : ∀ Y z Φ, IsPattern ℓ τ R Y z Φ → patField θ₀ θ₁ B ℓ τ R Y z = patVal θ₀ θ₁ B ℓ τ R Y Φ)
    (Cψ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∃ r C : ℝ, 0 ≤ C ∧ ∀ S : Finset Site, S.Nonempty → ∀ ψ, WallCut ℓ Cψ S ψ →
      let U : Mob S.card → ℝ := frozenEnergy m n ℓ S
      let ξ : Mob S.card → Mob S.card := crField θ₀ θ₁ ψ B ℓ τ R S
      let Λ := voronoiUnion ℓ S
      (2 * fieldKer B 0 - ε) * S.card - C * (boundary ℓ r S).card ≤ mean β Λ U (divg ξ) ∧
      mean β Λ U (traceSq ξ) ≤ (2 + ε) * S.card + C * (boundary ℓ r S).card := by
  obtain ⟨P,c₀,hc₀,hp⟩ := frz_hyp hn hm hl ha
  obtain ⟨r₀,K,hK,hk'⟩ := offPatch_count P hl ht R hc₀
  obtain ⟨A,hA,h⟩ := pointwise_traces hl ht ht' hR hmass hk hθ hc Cψ
  let M := A * (K + c₀⁻¹)
  have hM : 0 ≤ M := by unfold M; positivity
  filter_upwards [eventually_gt_atTop 0, absorb_mean hn hm hl ha hM hε] with β hb hu
  obtain ⟨r₁,C,hC,hu⟩ := hu
  refine ⟨max r₀ r₁,A*K+C,by positivity,fun S hS ψ hw => ?_⟩
  let E := frozenLaw hn hm hl ha hb hS
  let U : Mob S.card → ℝ := frozenEnergy m n ℓ S
  let ξ : Mob S.card → Mob S.card := crField θ₀ θ₁ ψ B ℓ τ R S
  obtain ⟨F,hF,he⟩ := smooth_extension hl ht ht' hθ hw hc S.card
  have hz := E.trace_estimates hF he (a := A*K*(boundary ℓ r₀ S).card) (b := M)
    (d := 2 * fieldKer B 0 * S.card) (by
      intro x hx hi
      have h1 := hk' S S.card _ _ (hp S hS) x hx hi
      have h2 := offHex_bound (hp S hS) hc₀ hx hi
      have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hA
      have h4 := h S ψ hw S.card x hi
      dsimp only at h4
      unfold M
      constructor <;> linarith only [h3,h4.1,h4.2])
  have h1 := mul_le_mul_of_nonneg_left (boundary_mono ℓ (le_max_left r₀ r₁) S) (mul_nonneg hA hK)
  have h2 := mul_le_mul_of_nonneg_left (boundary_mono ℓ (le_max_right r₀ r₁) S) hC
  have h3 := hu S hS
  unfold meanExcess at h3
  dsimp only at hz ⊢
  constructor <;> linarith only [hz.1,hz.2,h1,h2,h3]

end LJ.Low
