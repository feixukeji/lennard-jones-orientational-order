import LJLow.CrDirection
import LJLow.CrMoments

/-! # Differentiating the Boltzmann density on the support of a field -/

open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace LJ.Low
open LJ LowStatement

variable {N : ℕ} {m n ℓ β c : ℝ} {S : Finset Site} {F : Mob N → Mob N} {x : Mob N}

/-- The ensemble data required for integration by parts. -/
structure FrozenLaw (m n ℓ β : ℝ) (S : Finset Site) (N : ℕ) : Prop where
  hn : 2 < n
  hm : n < m
  hl : 0 < ℓ
  hb : 0 < β
  ens : Ens (voronoiUnion ℓ S) (N := N) (frozenEnergy m n ℓ S) (crystalEnergy m n ℓ S)

lemma frozenLaw (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) (ha : ℓ ≤ Gen.spacing m n)
    (hb : 0 < β) (hS : S.Nonempty) : FrozenLaw m n ℓ β S S.card :=
  ⟨hn,hm,hl,hb,frozen_ens hn hm hl S ha hS (frozenBox_voronoi hl S)⟩

lemma bounded_integrable {g f : Mob N → ℝ} (hℓ : 0 < ℓ)
    (hg : IntegrableOn g (confs (voronoiUnion ℓ S) N)) (hf : Continuous f) :
    IntegrableOn (fun x => f x * g x) (confs (voronoiUnion ℓ S) N) := by
  obtain ⟨C, hc⟩ := (compact_confs hℓ S N).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.bdd_mul hg hf.aestronglyMeasurable
    ((ae_restrict_mem (compact_confs hℓ S N).measurableSet).mono hc)

namespace FrozenLaw

variable (E : FrozenLaw m n ℓ β S N)
include E
local notation "U" => (frozenEnergy m n ℓ S (ι := Fin N))
local notation "H" => (softEnergy m n ℓ S (N := N))
local notation "D" => (confs (voronoiUnion ℓ S) N)
local notation "w" => (fun x : Mob N => Real.exp (-β * U x))

lemma smooth : ContDiff ℝ ∞ H := softEnergy_smooth E.hn E.hm E.hl S N

lemma line_energy (hx : x ∈ D) {u : Mob N}
    (hu : ∀ i k : Fin N, ‖x i - x k‖ < 8 / 10 * ℓ → u i = u k) :
    HasLineDerivAt ℝ U (fderiv ℝ H x u) x u := by
  have h := ((E.smooth.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt u)
  unfold HasLineDerivAt at h ⊢
  have ha : Tendsto (fun t : ℝ => x + t • u) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous fun t : ℝ => x + t • u by fun_prop).tendsto 0
  refine (h.add_const (coreEnergy m n ℓ x)).congr_of_eventuallyEq ?_
  filter_upwards [ha.eventually (frozen_decomposition E.hn E.hm E.hl hx), move_small E.hl x u] with t h1 h2
  exact h1.trans (congrArg (H (x + t • u) + ·) (core_constant m n E.hl hu h2))

lemma score_eq (hF : SmoothField ℓ S F) (hx : x ∈ D) (hi : Function.Injective x) :
    crA β U F x = crA β H F x := by
  have h : ContDiffAt ℝ ∞ U x :=
    (E.smooth.contDiffAt.add (coreEnergy_smooth m n ℓ hi)).congr_of_eventuallyEq
      (frozen_decomposition E.hn E.hm E.hl hx)
  have ha := (h.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt (F x)
  have hb := E.line_energy hx (u := F x) (fun i j hij => by
    by_cases he : i = j
    · rw [he]
    · rw [hF.pair x i j he hij, hF.pair x j i (Ne.symm he) (by rwa [norm_sub_rev])])
  unfold crA
  rw [ha.unique hb]

lemma score_ae {ξ : Mob N → Mob N} (hF : SmoothField ℓ S F)
    (he : ∀ x ∈ distinctTags ℓ S N, ξ =ᶠ[𝓝 x] F) :
    crA β U ξ =ᵐ[volume.restrict D] crA β H F := by
  filter_upwards [ae_restrict_mem E.ens.measBox, ae_restrict_of_ae ae_injective] with x hx hi
  have hx' := he x (elim_injective E.hl S hi hx)
  refine Eq.trans ?_ (E.score_eq hF hx hi)
  unfold crA divg
  rw [hx'.eq_of_nhds, hx'.fderiv_eq]

lemma test_line (hF : SmoothField ℓ S F) (j : Coord N)
    (hx : x ∈ tsupport (fun y => entry j (F y))) {g : Mob N → ℝ} {b : ℝ}
    (hg : x ∈ D → HasLineDerivAt ℝ g b x (dirVec j)) :
    HasLineDerivAt ℝ ((D).indicator (fun y => g y * w y))
      ((D).indicator (fun y => (b - β * fderiv ℝ H y (dirVec j) * g y) * w y) x) x (dirVec j) := by
  unfold HasLineDerivAt
  by_cases hd : x ∈ D
  · rw [indicator_of_mem hd]
    have hu := E.line_energy hd (support_direction hF j hx)
    specialize hg hd
    unfold HasLineDerivAt at hu hg
    have hp := hg.mul ((hu.const_mul (-β)).exp)
    simp only [zero_smul, add_zero] at hp
    have he : (b - β * fderiv ℝ H x (dirVec j) * g x) * w x =
        b * w x + g x * (w x * (-β * fderiv ℝ H x (dirVec j))) := by ring
    rw [he]
    refine hp.congr_of_eventuallyEq ?_
    filter_upwards [move_small E.hl x (dirVec j)] with t ht
    exact indicator_of_mem ((moving_conf E.hl hF j hx ht).mpr hd) _
  · rw [indicator_of_notMem hd]
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [move_small E.hl x (dirVec j)] with t ht
    exact indicator_of_notMem (fun hc => hd ((moving_conf E.hl hF j hx ht).mp hc)) _

end FrozenLaw
end LJ.Low
