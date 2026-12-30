import LJLow.CrGlaeser

/-! # Bounds for the derivatives of labelled products -/

open Set Filter Topology
open scoped ContDiff
namespace LJ.Low
open LJ LowStatement
variable {S : Finset Site} {N R : ℕ} {ℓ τ C : ℝ} {θ₀ θ₁ : ℝ → ℝ} {x : Mob N}

lemma tagD_le (j : Tag S N) : ‖tagD j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [one_mul]
  cases j with
  | inl i => exact norm_le_pi_norm _ i
  | inr p => simp [tagD]

lemma tag_factor_norm {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (i j : Tag S N) (ℓ : ℝ) (x : Mob N) :
    ‖fderiv ℝ (fun y => f (atTag ℓ y i - atTag ℓ y j)) x‖ ≤
      2 * ‖fderiv ℝ f (atTag ℓ x i - atTag ℓ x j)‖ := by
  have hd := (tag_deriv ℓ x i).fun_sub (tag_deriv ℓ x j)
  have hu := (hf.differentiable (by simp) _).hasFDerivAt.comp x hd
  simp only [Function.comp_def] at hu
  rw [hu.fderiv, mul_comm]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (norm_sub_le _ _).trans (by linarith [tagD_le i,tagD_le j])

/-- Track the range and derivative at a single configuration together. -/
structure CutAt (x : Mob N) (f : Mob N → ℝ) (C : ℝ) : Prop where
  range : f x ∈ Icc (0 : ℝ) 1
  diff : DifferentiableAt ℝ f x
  bound : ‖fderiv ℝ f x‖ ≤ C

lemma CutAt.mul {f g : Mob N → ℝ} {A B : ℝ} (hf : CutAt x f A) (hg : CutAt x g B) :
    CutAt x (fun y => f y * g y) (A+B) := by
  refine ⟨⟨mul_nonneg hf.range.1 hg.range.1,
    (mul_le_of_le_one_right hf.range.1 hg.range.2).trans hf.range.2⟩, hf.diff.mul hg.diff, ?_⟩
  change ‖fderiv ℝ (f * g) x‖ ≤ _
  rw [fderiv_mul hf.diff hg.diff, add_comm A]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hf.range.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hf.range.2).trans hg.bound
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hg.range.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hg.range.2).trans hf.bound

lemma CutAt.prod {ι : Type*} (s : Finset ι) {f : ι → Mob N → ℝ} (h : ∀ i ∈ s, CutAt x (f i) C) :
    CutAt x (fun y => ∏ i ∈ s, f i y) (s.card * C) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp, by simp⟩
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [add_comm]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h _ (Finset.mem_insert_of_mem hi))

noncomputable def nearTags (hl : 0 < ℓ) (S : Finset Site) (x : Mob N) (z : Plane) (r : ℝ) :
    Finset (Tag S N) := (finite_tags hl x z r).toFinset

lemma mem_nearTags {hl : 0 < ℓ} {z : Plane} {r : ℝ} {j : Tag S N} :
    j ∈ nearTags hl S x z r ↔ ‖atTag ℓ x j - z‖ ≤ r := Set.Finite.mem_toFinset _

open Classical in
lemma sep_product_local (hl : 0 < ℓ) (hθ : Cutoffs θ₀ θ₁)
    (hi : Function.Injective (atTag (S := S) ℓ x)) {d : ℝ} (z : Plane)
    (i : Tag S N) (hz : ‖atTag ℓ x i - z‖ ≤ d) :
    (fun y => ∏ᶠ w ∈ frozenConf ℓ S y \ {atTag ℓ y i}, θ₁ (‖w - atTag ℓ y i‖ / ℓ))
      =ᶠ[𝓝 x] fun y => ∏ j ∈ (nearTags hl S x z (2 * ℓ + d)).erase i,
        sepFactor θ₁ ℓ (atTag ℓ y j - atTag ℓ y i) := by
    let T := (nearTags hl S x z (2 * ℓ + d)).erase i
    filter_upwards [tag_inj_near hl hi, Metric.ball_mem_nhds x (half_pos hl)] with y hy hd
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hd
    rw [← tag_range, finprod_mem_eq_prod_of_subset _ (t := T.image (atTag ℓ y)) ?_ ?_, Finset.prod_image hy.injOn]
    · rfl
    · rintro w ⟨⟨⟨j,rfl⟩,hne⟩,hs⟩
      refine Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr ⟨fun h => hne (by rw [h]; rfl),mem_nearTags.mpr ?_⟩,rfl⟩
      by_contra! h
      exact hs (hθ.one₁ _ ((le_div_iff₀ hl).mpr (by
        linarith [tag_lower ℓ x y j i, norm_sub_le_norm_sub_add_norm_sub (atTag ℓ x j) (atTag ℓ x i) z])))
    · intro w hw
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
      exact ⟨⟨j,rfl⟩, fun he => (Finset.mem_erase.mp hj).1 (hy he)⟩

lemma sep_product_bound (hl : 0 < ℓ) (hθ : Cutoffs θ₀ θ₁) (hc : 0 ≤ C)
    (hC : ∀ x, ‖fderiv ℝ (sepFactor θ₁ ℓ) x‖ ≤ C * √(1 - sepFactor θ₁ ℓ x))
    (hi : Function.Injective (atTag (S := S) ℓ x)) {d : ℝ} (z : Plane)
    (i : Tag S N) (hz : ‖atTag ℓ x i - z‖ ≤ d) :
    CutAt x (fun y => ∏ᶠ w ∈ frozenConf ℓ S y \ {atTag ℓ y i}, θ₁ (‖w - atTag ℓ y i‖ / ℓ))
      (2 * C * √((nearTags hl S x z (2 * ℓ + d)).card : ℝ)) := by
  classical
  let T := (nearTags hl S x z (2 * ℓ + d)).erase i
  let f := fun j : Tag S N => fun y => sepFactor θ₁ ℓ (atTag ℓ y j - atTag ℓ y i)
  have he : (fun y => ∏ᶠ w ∈ frozenConf ℓ S y \ {atTag ℓ y i}, θ₁ (‖w - atTag ℓ y i‖ / ℓ))
      =ᶠ[𝓝 x] fun y => ∏ j ∈ T, f j y :=
    sep_product_local hl hθ hi z i hz
  have hs := sepFactor_smooth hθ ℓ
  have hd : ∀ j ∈ T, DifferentiableAt ℝ (f j) x := fun j _ =>
    (hs.comp ((tag_smooth ℓ j).sub (tag_smooth ℓ i))).differentiable (by simp) x
  have hu : ∀ j ∈ T, f j x ∈ Icc (0:ℝ) 1 := fun _ _ => hθ.mem₁ _
  refine ⟨?_, (tag_prod_at T f hd).congr_of_eventuallyEq he, ?_⟩
  · rw [he.eq_of_nhds]
    exact ⟨Finset.prod_nonneg fun j hj => (hu j hj).1,
      Finset.prod_le_one₀ (fun j hj => (hu j hj).1) fun j hj => (hu j hj).2⟩
  · rw [he.fderiv_eq]
    refine (product_derivative T f x (C := 2*C) (by positivity) hd hu ?_).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast Finset.card_erase_le (s := nearTags hl S x z (2 * ℓ + d)) (a := i))) (by positivity))
    intro j _
    rw [mul_assoc]
    exact (tag_factor_norm hs j i ℓ x).trans (mul_le_mul_of_nonneg_left (hC _) (by norm_num))

lemma bond_product_bound (hθ : Cutoffs θ₀ θ₁) (hc : 0 ≤ C)
    (hC : ∀ z, ‖fderiv ℝ (bondFactor θ₀ ℓ τ) z‖ ≤ C)
    (L : Site → Tag S N) (R : ℕ) (x : Mob N) :
    CutAt x (fun y => ∏ v ∈ patSet R, ∏ k ∈ ({0,1,2} : Finset (Fin 6)),
      if v + Local.eu k ∈ patSet R then bondFactor θ₀ ℓ τ
        (atTag ℓ y (L (v + Local.eu k)) - atTag ℓ y (L v)) else 1)
      ((patSet R).card * (3 * (2 * C))) := by
  have h3 : (3:ℝ) = (({0,1,2} : Finset (Fin 6)).card : ℝ) := by norm_num
  rw [h3]
  refine CutAt.prod _ (fun v _ => CutAt.prod _ (fun k _ => ?_))
  split_ifs
  · have hs := bondFactor_smooth hθ ℓ τ
    exact ⟨hθ.mem₀ _, (hs.comp ((tag_smooth ℓ _).sub (tag_smooth ℓ _))).differentiable (by simp) x,
      (tag_factor_norm hs _ _ ℓ x).trans (mul_le_mul_of_nonneg_left (hC _) (by norm_num))⟩
  · exact ⟨⟨zero_le_one,le_rfl⟩,differentiableAt_const _, by simp; positivity⟩

end LJ.Low
