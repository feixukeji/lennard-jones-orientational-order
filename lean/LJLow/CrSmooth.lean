import LJLow.CrLocal

/-! # Removing the collision set from the vector field

The labelled configurations with distinct positions are dense and open.
The continuous representatives on overlapping balls agree on this dense
set. The extension therefore has all the derivatives of each local formula.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace LJ.Low
open LJ LowStatement

variable {N R : ℕ} {S B : Finset Site} {ℓ τ Cψ : ℝ} {θ₀ θ₁ : ℝ → ℝ}
  {ψ : Plane → ℝ} {x : Fin N → Plane}

def distinctTags (ℓ : ℝ) (S : Finset Site) (N : ℕ) :=
  {x : Fin N → Plane | Function.Injective (atTag (S := S) ℓ x)}

theorem dense_tags (hℓ : 0 < ℓ) (S : Finset Site) (N : ℕ) : Dense (distinctTags ℓ S N) :=
  Measure.dense_of_ae (ae_tags hℓ S N)

theorem open_tags (hℓ : 0 < ℓ) (S : Finset Site) (N : ℕ) : IsOpen (distinctTags ℓ S N) :=
  isOpen_iff_mem_nhds.mpr fun _ hi => tag_inj_near hℓ hi

/-- Continuous extension by limits from distinct configurations. -/
noncomputable def extendTags {E : Type*} [TopologicalSpace E] [Nonempty E] (ℓ : ℝ) (S : Finset Site)
    (f : (Fin N → Plane) → E) (x : Fin N → Plane) : E :=
  limUnder (𝓝[distinctTags ℓ S N] x) f

lemma extendTags_eq {E : Type*} [TopologicalSpace E] [Nonempty E] [T2Space E]
    (hℓ : 0 < ℓ) {f g : (Fin N → Plane) → E} (hg : ContinuousAt g x)
    (h : ∀ᶠ y in 𝓝 x, y ∈ distinctTags ℓ S N → f y = g y) :
    extendTags ℓ S f x = g x := by
  have := mem_closure_iff_nhdsWithin_neBot.mp (dense_tags hℓ S N x)
  have he : g =ᶠ[𝓝[distinctTags ℓ S N] x] f := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hi
    exact (hy hi).symm
  exact ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' he).limUnder_eq

lemma extendTags_local {E : Type*} [TopologicalSpace E] [Nonempty E] [T2Space E]
    (hℓ : 0 < ℓ) {f g : (Fin N → Plane) → E} (hg : Continuous g)
    (h : ∀ᶠ y in 𝓝 x, y ∈ distinctTags ℓ S N → f y = g y) :
    extendTags ℓ S f =ᶠ[𝓝 x] g :=
  h.eventually_nhds.mono fun _ hh => extendTags_eq hℓ hg.continuousAt hh

/-- Regularity and support information for the field. The support
separation is stated on labelled points, including repeated positions. -/
structure SmoothField (ℓ : ℝ) (S : Finset Site) {N : ℕ}
    (F : (Fin N → Plane) → Fin N → Plane) : Prop where
  smooth : ContDiff ℝ ∞ F
  wall : ∀ x i p, p ∉ S → ‖x i - triPoint ℓ p‖ < 2 * ℓ → F x i = 0
  pair : ∀ x i j, i ≠ j → ‖x i - x j‖ < 8 / 10 * ℓ → F x i = 0

theorem smooth_extension (hℓ : 0 < ℓ) (ht : 0 < τ) (ht' : τ ≤ 1/100) (hθ : Cutoffs θ₀ θ₁)
    (hψ : WallCut ℓ Cψ S ψ)
    (hc : ∀ Y x Φ, IsPattern ℓ τ R Y x Φ → patField θ₀ θ₁ B ℓ τ R Y x = patVal θ₀ θ₁ B ℓ τ R Y Φ)
    (N : ℕ) :
    ∃ F : (Fin N → Plane) → Fin N → Plane, SmoothField ℓ S F ∧
      ∀ x ∈ distinctTags ℓ S N, crField θ₀ θ₁ ψ B ℓ τ R S =ᶠ[𝓝 x] F := by
  let ξ : (Fin N → Plane) → Fin N → Plane := crField θ₀ θ₁ ψ B ℓ τ R S
  let F := fun (x : Fin N → Plane) i => extendTags ℓ S (fun y => ξ y i) x
  have hl : ∀ x i, ∃ f : (Fin N → Plane) → Plane, ContDiff ℝ ∞ f ∧
      ∀ᶠ y in 𝓝 x, y ∈ distinctTags ℓ S N → ξ y i = f y := by
    intro x i
    obtain ⟨f, hf, he⟩ := local_crField hℓ ht ht' hθ hψ hc x i
    refine ⟨f,hf,?_⟩
    filter_upwards [Metric.ball_mem_nhds x (show 0 < τ * ℓ / 80 by positivity)] with y hy
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy
    exact he y hy
  have hs : ContDiff ℝ ∞ F := by
    refine contDiff_pi.mpr fun i => contDiff_iff_contDiffAt.mpr fun x => ?_
    obtain ⟨f,hf,he⟩ := hl x i
    exact hf.contDiffAt.congr_of_eventuallyEq (extendTags_local hℓ hf.continuous he)
  have heq : ∀ x ∈ distinctTags ℓ S N, ξ x = F x := by
    intro x hx
    funext i
    obtain ⟨f,hf,he⟩ := hl x i
    exact (he.self_of_nhds hx).trans (extendTags_eq hℓ hf.continuous.continuousAt he).symm
  refine ⟨F, ⟨hs, ?_, ?_⟩, fun x hx => ?_⟩
  · intro x i p hp hd
    refine extendTags_eq hℓ (g := fun _ => 0) continuousAt_const ?_
    have hu : Continuous fun y : Fin N → Plane => ‖y i - triPoint ℓ p‖ := by fun_prop
    filter_upwards [(hu.tendsto x).eventually (gt_mem_nhds hd)] with y hy _
    exact crField_wall hψ hp hy.le
  · intro x i j hij hd
    refine extendTags_eq hℓ (g := fun _ => 0) continuousAt_const ?_
    have hu : Continuous fun y : Fin N → Plane => ‖y i - y j‖ := by fun_prop
    filter_upwards [(hu.tendsto x).eventually (gt_mem_nhds hd)] with y hy hi
    have hj : y j ≠ y i := fun h => hij (Sum.inl.inj
      ((show Function.Injective (atTag (S := S) ℓ y) from hi) (a₁ := .inl i) (a₂ := .inl j) h.symm))
    exact crField_close (Or.inl ⟨j,rfl⟩) hj (by rw [norm_sub_rev]; exact hy.le)
  · exact (tag_inj_near hℓ hx).mono fun y hy => heq y hy

end LJ.Low
