import LJLow.CrPerturb
import LJLow.ProofHeat

/-!
# Smooth local representatives of the pattern field

Work with the labels before taking the set of positions. At a collision the
representative retains the multiplicities of the separation factors. Its
value there will not enter any integral.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace LJ.Low
open LJ LowStatement

variable {N R : ℕ} {S B : Finset Site} {ℓ τ Cψ : ℝ} {θ₀ θ₁ : ℝ → ℝ}
  {ψ : Plane → ℝ} {x : Fin N → Plane}

lemma ae_tags (hℓ : 0 < ℓ) (S : Finset Site) (N : ℕ) :
    ∀ᵐ x : Fin N → Plane, Function.Injective (atTag (S := S) ℓ x) := by
  have h : ∀ᵐ x : Fin N → Plane, ∀ i p, x i ≠ triPoint ℓ p := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun p => ?_
    exact Measure.ae_eval_ne (fun _ : Fin N => (volume : Measure Plane)) i (triPoint ℓ p)
  filter_upwards [h, ae_injective] with x hx hi
  exact hi.sumElim (fun _ _ he => Subtype.ext (triPoint_injective hℓ he)) (fun i p => hx i p.1)

lemma tag_smooth (ℓ : ℝ) (j : Tag S N) : ContDiff ℝ ∞ (fun y => atTag ℓ y j) := by
  rcases j with i | p
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Plane) i).contDiff
  · exact contDiff_const

private lemma factor_smooth (hθ : Cutoffs θ₀ θ₁) (ℓ : ℝ) :
    ContDiff ℝ ∞ fun v : Plane => θ₁ (‖v‖ / ℓ) := by
  refine contDiff_iff_contDiffAt.mpr fun v => ?_
  by_cases hv : v = 0
  · subst v
    have ht : Continuous fun w : Plane => ‖w‖ / ℓ := by fun_prop
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(ht.tendsto 0).eventually (gt_mem_nhds
      (show ‖(0 : Plane)‖ / ℓ < 0.85 by norm_num))] with w hw
    exact hθ.zero₁ _ hw.le
  · exact hθ.smooth₁.contDiffAt.comp v ((contDiffAt_id.norm ℝ hv).div_const ℓ)

lemma product_smooth {ι : Type*} (s : Finset ι) {f : ι → (Fin N → Plane) → ℝ}
    (h : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) : ContDiff ℝ ∞ (fun y => ∏ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact contDiff_const
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h _ (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- On distinct configurations near x only a fixed finite set of labels
can change a given separation product. -/
lemma local_separation (hℓ : 0 < ℓ) (hθ : Cutoffs θ₀ θ₁) (x : Fin N → Plane) (i : Tag S N) :
    ∃ f : (Fin N → Plane) → ℝ, ContDiff ℝ ∞ f ∧
      ∀ y, ‖x - y‖ < ℓ / 2 → Function.Injective (atTag (S := S) ℓ y) →
        ∏ᶠ z ∈ frozenConf ℓ S y \ {atTag ℓ y i}, θ₁ (‖z - atTag ℓ y i‖ / ℓ) = f y := by
  classical
  let T := ((finite_tags (S := S) hℓ x (atTag ℓ x i) (2 * ℓ)).toFinset).erase i
  let f := fun j : Tag S N => fun y => θ₁ (‖atTag ℓ y j - atTag ℓ y i‖ / ℓ)
  refine ⟨fun y => ∏ j ∈ T, f j y, product_smooth T (f := f) ?_, fun y hd hy => ?_⟩
  · exact fun j _ => (factor_smooth hθ ℓ).comp ((tag_smooth ℓ j).sub (tag_smooth ℓ i))
  rw [← tag_range, finprod_mem_eq_prod_of_subset _ (t := T.image (atTag ℓ y)) ?_ ?_, Finset.prod_image hy.injOn]
  · rintro z ⟨⟨⟨j, rfl⟩, hne⟩, hs⟩
    refine Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨fun he => hne (by rw [he]; rfl), ?_⟩, rfl⟩
    rw [Set.Finite.mem_toFinset]
    change ‖atTag ℓ x j - atTag ℓ x i‖ ≤ 2 * ℓ
    by_contra! hc
    exact hs (hθ.one₁ _ ((le_div_iff₀ hℓ).mpr (by linarith [tag_lower ℓ x y j i])))
  · intro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨⟨j,rfl⟩, fun he => (Finset.mem_erase.mp hj).1 (hy he)⟩

lemma local_patch (hℓ : 0 < ℓ) (hθ : Cutoffs θ₀ θ₁) (x : Fin N → Plane)
    (L : Site → Tag S N) (B : Finset Site) (τ : ℝ) (R : ℕ) :
    ∃ f : (Fin N → Plane) → Plane, ContDiff ℝ ∞ f ∧
      ∀ y, ‖x - y‖ < ℓ / 2 → Function.Injective (atTag (S := S) ℓ y) →
        patVal θ₀ θ₁ B ℓ τ R (frozenConf ℓ S y) (atTag ℓ y ∘ L) = f y := by
  choose g hg he using fun v => local_separation hℓ hθ x (L v)
  let F := fun v (k : Fin 6) (y : Fin N → Plane) =>
    if v + Local.eu k ∈ patSet R then
      θ₀ ((‖atTag ℓ y (L (v + Local.eu k)) - atTag ℓ y (L v)‖ ^ 2 / ℓ ^ 2 - 1) / τ) else 1
  let G := fun y => ∏ v ∈ patSet R, ∏ k ∈ ({0,1,2} : Finset (Fin 6)), F v k y
  have hG : ContDiff ℝ ∞ G := by
    unfold G
    refine product_smooth _ (fun v _ => product_smooth _ (f := F v) fun k _ => ?_)
    unfold F
    split_ifs
    · exact hθ.smooth₀.comp (((((tag_smooth ℓ _).sub (tag_smooth ℓ _)).norm_sq ℝ).div_const _).sub contDiff_const |>.div_const _)
    · exact contDiff_const
  let P := fun y => ∑ v ∈ patSet R, fieldKer B v • atTag ℓ y (L v)
  have hP : ContDiff ℝ ∞ P := by
    refine contDiff_iff_contDiffAt.mpr fun y => ContDiffAt.sum fun v _ => ?_
    exact (tag_smooth ℓ (L v)).contDiffAt.const_smul _
  refine ⟨fun y => (G y * ∏ v ∈ patSet R, g v y) • P y,
    (hG.mul (product_smooth _ (f := g) (fun v _ => hg v))).smul hP, fun y hd hy => ?_⟩
  unfold patVal patCut
  simp only [Function.comp_apply, he _ _ hd hy]
  rfl

/-- If there is no active point nearby, use the zero function. Otherwise
anchor the formula at a single active point within half the stability radius. -/
theorem local_crField (hℓ : 0 < ℓ) (ht : 0 < τ) (ht' : τ ≤ 1/100) (hθ : Cutoffs θ₀ θ₁)
    (hψ : WallCut ℓ Cψ S ψ)
    (hc : ∀ Y x Φ, IsPattern ℓ τ R Y x Φ → patField θ₀ θ₁ B ℓ τ R Y x = patVal θ₀ θ₁ B ℓ τ R Y Φ)
    (x : Fin N → Plane) (i : Fin N) :
    ∃ f : (Fin N → Plane) → Plane, ContDiff ℝ ∞ f ∧
      ∀ y, ‖x - y‖ < τ * ℓ / 80 → Function.Injective (atTag (S := S) ℓ y) →
        crField θ₀ θ₁ ψ B ℓ τ R S y i = f y := by
  by_cases hu : ∃ y, ‖x - y‖ < τ * ℓ / 80 ∧ Function.Injective (atTag (S := S) ℓ y) ∧
      crField θ₀ θ₁ ψ B ℓ τ R S y i ≠ 0
  · obtain ⟨z, hz, hi, ha⟩ := hu
    obtain ⟨L, hL⟩ := active_of_nonzero hℓ ht hθ hi ha
    obtain ⟨f, hf, he⟩ := local_patch hℓ hθ x L B τ R
    have hw : ContDiff ℝ ∞ (fun y : Fin N → Plane => ψ (y i)) := hψ.smooth.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Plane) i).contDiff
    refine ⟨fun y => ψ (y i) • f y, hw.smul hf, fun y hy hj => ?_⟩
    have hd : ‖z - y‖ < τ * ℓ / 40 := by
      rw [norm_sub_rev] at hz
      linarith [norm_sub_le_norm_sub_add_norm_sub z x y]
    rw [crField, hc _ _ _ (hL.persist hℓ ht ht' hd),
      he y (by linarith [mul_le_mul_of_nonneg_right ht' hℓ.le]) hj]
  · exact ⟨fun _ => 0, contDiff_const, fun y hd hi => by_contra fun h => hu ⟨y,hd,hi,h⟩⟩

end LJ.Low
