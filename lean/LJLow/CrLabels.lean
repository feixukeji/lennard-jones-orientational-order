import LJLow.CrField
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Local coordinates for the field of Lemma 11.2 -/

open Set Filter Topology
namespace LJ.Low
open LJ LowStatement

abbrev Tag (S : Finset Site) (N : ℕ) := Fin N ⊕ {p : Site // p ∉ S}

variable {N R : ℕ} {S : Finset Site} {ℓ τ : ℝ} {θ₀ θ₁ : ℝ → ℝ}
  {x : Fin N → Plane}

noncomputable def atTag (ℓ : ℝ) (x : Fin N → Plane) : Tag S N → Plane :=
  Sum.elim x fun p => triPoint ℓ p.1

noncomputable def tagD : Tag S N → (Fin N → Plane) →L[ℝ] Plane :=
  Sum.elim (fun i => ContinuousLinearMap.proj i) fun _ => 0

lemma tag_deriv (ℓ : ℝ) (x : Fin N → Plane) (j : Tag S N) :
    HasFDerivAt (fun y => atTag ℓ y j) (tagD j) x := by
  cases j with
  | inl i => exact hasFDerivAt_apply i x
  | inr p => exact hasFDerivAt_const _ x

lemma tag_cont (ℓ : ℝ) (j : Tag S N) : Continuous fun y => atTag ℓ y j :=
  continuous_iff_continuousAt.mpr fun x => (tag_deriv ℓ x j).continuousAt

lemma tag_range (ℓ : ℝ) (S : Finset Site) (x : Fin N → Plane) :
    range (atTag (S := S) ℓ x) = frozenConf ℓ S x := by
  ext y
  constructor
  · rintro ⟨i | p, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨p.1, p.2, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr ⟨p,hp⟩, rfl⟩

lemma tag_change (ℓ : ℝ) (x y : Fin N → Plane) (j : Tag S N) :
    ‖atTag ℓ x j - atTag ℓ y j‖ ≤ ‖x - y‖ := by
  cases j with
  | inl i => exact norm_le_pi_norm (x - y) i
  | inr p => simp [atTag]

lemma tag_lower (ℓ : ℝ) (x y : Fin N → Plane) (i j : Tag S N) :
    ‖atTag ℓ x i - atTag ℓ x j‖ ≤ ‖atTag ℓ y i - atTag ℓ y j‖ + 2 * ‖x - y‖ := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub (atTag ℓ x i) (atTag ℓ y i) (atTag ℓ x j)
  have h2 := norm_sub_le_norm_sub_add_norm_sub (atTag ℓ y i) (atTag ℓ y j) (atTag ℓ x j)
  rw [norm_sub_rev (atTag ℓ y j) (atTag ℓ x j)] at h2
  linarith [tag_change ℓ x y i, tag_change ℓ x y j]

lemma finite_tags (hℓ : 0 < ℓ) (x : Fin N → Plane) (z : Plane) (r : ℝ) :
    {j : Tag S N | ‖atTag ℓ x j - z‖ ≤ r}.Finite := by
  have hf : {p : Site | ‖triPoint ℓ p - z‖ ≤ r}.Finite := by
    simpa only [mem_closedBall_zero_iff, sub_eq_add_neg] using
      Local.finite_lattice hℓ (A := Metric.closedBall 0 r) Metric.isBounded_closedBall (-z)
  have hs : ((Subtype.val : {p : Site // p ∉ S} → Site) ⁻¹' {p | ‖triPoint ℓ p - z‖ ≤ r}).Finite :=
    hf.preimage Subtype.val_injective.injOn
  refine (((Set.finite_univ (α := Fin N)).image (Sum.inl : Fin N → Tag S N)).union
    (hs.image (Sum.inr : {p : Site // p ∉ S} → Tag S N))).subset ?_
  rintro (i | p) h
  · exact Or.inl ⟨i, mem_univ _, rfl⟩
  · exact Or.inr ⟨p, h, rfl⟩

lemma tag_inj_near (hℓ : 0 < ℓ) (hi : Function.Injective (atTag (S := S) ℓ x)) :
    ∀ᶠ y in 𝓝 x, Function.Injective (atTag (S := S) ℓ y) := by
  have hv : ∀ i : Fin N, ∀ᶠ y in 𝓝 x, ∀ j : Tag S N, atTag ℓ y j = y i → j = .inl i := by
    intro i
    have h1 : ∀ᶠ y in 𝓝 x, ∀ j ∈ {j : Tag S N | ‖atTag ℓ x j - x i‖ ≤ 2}, atTag ℓ y j = y i → j = .inl i := by
      refine (eventually_all_finite (finite_tags hℓ x (x i) 2)).mpr fun j _ => ?_
      by_cases he : j = Sum.inl i
      · exact .of_forall fun _ _ => he
      · filter_upwards [(isOpen_ne_fun (tag_cont ℓ j) (continuous_apply i)).mem_nhds
          (show atTag ℓ x j ≠ x i from fun h => he (hi (a₂ := Sum.inl i) h))] with y hy
        exact fun h => (hy h).elim
    filter_upwards [h1, Metric.ball_mem_nhds x one_pos] with y hy hd j he
    apply hy j _ he
    have h := tag_lower ℓ x y j (.inl i)
    change ‖atTag ℓ x j - x i‖ ≤ ‖atTag ℓ y j - y i‖ + 2 * ‖x - y‖ at h
    rw [he, sub_self, norm_zero] at h
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hd
    exact h.trans (by linarith)
  filter_upwards [eventually_all.mpr hv] with y hy
  rintro (i | p) (j | q) he
  · exact (hy i _ he.symm).symm
  · exact (hy i _ he.symm).symm
  · exact hy j _ he
  · exact hi he

lemma tag_prod_at {ι : Type*} (T : Finset ι) (f : ι → (Fin N → Plane) → ℝ)
    (h : ∀ j ∈ T, DifferentiableAt ℝ (f j) x) :
    DifferentiableAt ℝ (fun y => ∏ j ∈ T, f j y) x := by
  classical
  exact (HasFDerivAt.finsetProd fun j hj => (h j hj).hasFDerivAt).differentiableAt

/-- Near distinct particles the infinite product reduces to the same
finite set of labels, even if some factors become constant. -/
lemma tag_product_diff (hℓ : 0 < ℓ) (hi : Function.Injective (atTag (S := S) ℓ x))
    (hθ : Cutoffs θ₀ θ₁) (i : Tag S N) :
    DifferentiableAt ℝ (fun y => ∏ᶠ z ∈ frozenConf ℓ S y \ {atTag ℓ y i},
      θ₁ (‖z - atTag ℓ y i‖ / ℓ)) x := by
  classical
  let T := ((finite_tags (S := S) hℓ x (atTag ℓ x i) (2 * ℓ)).toFinset).erase i
  let f := fun j : Tag S N => fun y => θ₁ (‖atTag ℓ y j - atTag ℓ y i‖ / ℓ)
  have hd : DifferentiableAt ℝ (fun y => ∏ j ∈ T, f j y) x := by
    refine tag_prod_at T f fun j hj => ?_
    have hne : atTag ℓ x j - atTag ℓ x i ≠ 0 :=
      sub_ne_zero.mpr (hi.ne (Finset.mem_erase.mp hj).1)
    have hu := ((tag_deriv ℓ x j).differentiableAt.sub (tag_deriv ℓ x i).differentiableAt).norm ℝ hne
    unfold f
    simp only [div_eq_mul_inv]
    exact (hθ.smooth₁.differentiable (by simp) _).comp x (hu.mul_const ℓ⁻¹)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [tag_inj_near hℓ hi, Metric.ball_mem_nhds x (half_pos hℓ)] with y hy hdist
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hdist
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

end LJ.Low
