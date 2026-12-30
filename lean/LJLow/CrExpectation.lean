import LJLow.CrIBP

/-! # The mean score, the covariance identity, and finite moments -/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace LJ.Low
open LJ LowStatement

namespace FrozenLaw
variable {N : ℕ} {m n ℓ β : ℝ} {S : Finset Site} {F ξ : Mob N → Mob N}
    (E : FrozenLaw m n ℓ β S N)
include E

local notation "U" => (frozenEnergy m n ℓ S (ι := Fin N))
local notation "H" => (softEnergy m n ℓ S (N := N))
local notation "D" => (confs (voronoiUnion ℓ S) N)
local notation "w" => (fun x : Mob N => Real.exp (-β * U x))
local notation "avg" => (mean β (voronoiUnion ℓ S) U)

set_option linter.unusedSectionVars false in
lemma avg_congr {f g : Mob N → ℝ} (h : f =ᵐ[volume.restrict D] g) : avg f = avg g := by
  unfold mean
  exact congrArg (· / _) (integral_congr_ae (h.mono fun _ he => congrArg (· * _) he))

lemma avg_add {f g : Mob N → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun x => f x + g x) = avg f + avg g := by
  unfold mean
  simp_rw [add_mul]
  rw [integral_add (E.weight_int hf) (E.weight_int hg), add_div]

set_option linter.unusedSectionVars false in
lemma avg_scale (r : ℝ) (f : Mob N → ℝ) :
    avg (fun x => r * f x) = r * avg f := by
  unfold mean
  simp_rw [mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

lemma ibp_smooth (hF : SmoothField ℓ S F) {g : Mob N → ℝ} (hg : ContDiff ℝ ∞ g) :
    avg (fun x => crA β H F x * g x) = avg (fun x => fderiv ℝ g x (F x)) :=
  E.ibp hF (hg.continuous_fderiv (by simp)) (E.weight_int hg.continuous)
    fun j x _ _ => (hg.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _

lemma mean_score (hF : SmoothField ℓ S F) : avg (crA β H F) = 0 := by
  have he := E.ibp_smooth hF (contDiff_const (c := (1 : ℝ)))
  simp only [mul_one, fderiv_const_apply, _root_.zero_apply] at he
  rw [he]
  simp [mean]

lemma centered_int : IntegrableOn (fun x => (U x - avg U) * w x) D := by
  simpa only [pow_one] using (E.ens.shift (avg U)).integrable_pow E.hb 1

lemma moments (hF : SmoothField ℓ S F) (he : ∀ x ∈ distinctTags ℓ S N, ξ =ᶠ[𝓝 x] F) :
    ScoreMoments β (voronoiUnion ℓ S) U (crA β U ξ) := by
  have h := (crA_smooth β E.smooth hF.smooth).continuous
  have ha := E.score_ae hF he
  refine ⟨(E.weight_int h).congr ?_, (E.weight_int (h.pow 2)).congr ?_,
    (bounded_integrable E.hl E.centered_int h).congr ?_, (E.avg_congr ha).trans (E.mean_score hF)⟩
  · filter_upwards [ha] with x hx
    rw [hx]
  · filter_upwards [ha] with x hx
    rw [hx, Pi.pow_apply]
  · filter_upwards [ha] with x hx
    rw [hx]; ring

lemma mean_divg (hF : SmoothField ℓ S F) :
    β * avg (fun x => fderiv ℝ H x (F x)) = avg (divg F) := by
  have hd := (divg_smooth hF.smooth).continuous
  have hu := E.avg_add (crA_smooth β E.smooth hF.smooth).continuous hd
  rw [E.mean_score hF, zero_add] at hu
  simp only [crA, sub_add_cancel] at hu
  rwa [← E.avg_scale β]

/-- The mixed moment equals the expected divergence of the actual field. -/
lemma covariance (hF : SmoothField ℓ S F) (he : ∀ x ∈ distinctTags ℓ S N, ξ =ᶠ[𝓝 x] F) :
    β * avg (fun x => (U x - avg U) * crA β U ξ x) = avg (divg ξ) := by
  have hg := E.ibp hF (E.smooth.continuous_fderiv (by simp)) E.centered_int
    (fun j x hx hd => by
      have h := E.line_energy hd (support_direction hF j hx)
      unfold HasLineDerivAt at h ⊢
      exact h.sub_const _)
  have h1 : avg (fun x => (U x - avg U) * crA β U ξ x) =
      avg (fun x => crA β H F x * (U x - avg U)) := by
    refine E.avg_congr ?_
    filter_upwards [E.score_ae hF he] with x hx
    rw [hx, mul_comm]
  rw [h1, hg, E.mean_divg hF]
  refine E.avg_congr ?_
  filter_upwards [ae_restrict_of_ae (ae_tags E.hl S N)] with x hx
  unfold divg
  rw [(he x hx).fderiv_eq]

end FrozenLaw

/-- All finite-volume existence clauses of Corollary 11.7, with no
temperature limit or moment hypothesis. -/
theorem criterion_integrability {m n ℓ : ℝ} (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ)
    (ha : ℓ ≤ Gen.spacing m n) (B : Finset Site) (hB : ∀ v ∈ B, rot60 v ∈ B)
    (R : ℕ) (hR : 1 ≤ R) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ θ₀ θ₁, Cutoffs θ₀ θ₁ →
    ∀ β : ℝ, 0 < β → ∀ S : Finset Site, S.Nonempty → ∀ Cψ ψ, WallCut ℓ Cψ S ψ →
      let U : Mob S.card → ℝ := frozenEnergy m n ℓ S
      let ξ : Mob S.card → Mob S.card := crField θ₀ θ₁ ψ B ℓ τ R S
      let W := crW m n ℓ β B R τ θ₀ θ₁ S ψ
      ScoreMoments β (voronoiUnion ℓ S) U (crA β U ξ) ∧
      IntegrableOn (fun x => W x ^ 2 * Real.exp (-β * U x)) (confs (voronoiUnion ℓ S) S.card) := by
  obtain ⟨t, ht, hc⟩ := patternChoice hR
  refine ⟨min t (1/100), lt_min ht (by norm_num), ?_⟩
  intro τ hτ h θ₀ θ₁ hθ β hb S hS Cψ ψ hψ
  obtain ⟨F,hF,he⟩ := smooth_extension hl hτ (le_min_iff.mp h).2 hθ hψ
    (hc ℓ τ hl hτ (le_min_iff.mp h).1 B hB θ₀ θ₁) S.card
  have E := frozenLaw hn hm hl ha hb hS
  have H := E.moments hF he
  exact ⟨H, score_second E.ens hb H (1/2)⟩

end LJ.Low
