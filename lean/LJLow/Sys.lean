import LJLow.VarC
import LJLow.Rigid
import LJLow.Dil

/-!
# Systems of moving particles, their translates, and fixed points

The three boundary conditions are treated together.  A system has `N` moving particles, a group `K` of
translations (trivial, or the lattice of the torus) and fixed points.  This file contains the second
difference of the energy under dilations of a part of the particles.
-/

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

namespace LJ.Low

open LJ LowStatement

/-- `N` moving particles, a group of translations, and fixed points. -/
structure Sys (N : ℕ) where
  K : Type
  [grp : AddCommGroup K]
  F : Type
  b : K →+ Plane
  f : F → Plane

attribute [instance] Sys.grp

namespace Sys
variable {N : ℕ} (A : Sys N)

/-- The indices of the points of the configuration. -/
abbrev J : Type := (Fin N × A.K) ⊕ A.F

/-- The points of the configuration. -/
def pt (x : Fin N → Plane) : A.J → Plane := Sum.elim (fun q => x q.1 + A.b q.2) A.f

/-- The weights in the energy. -/
noncomputable def wt : A.J → ℝ := Sum.elim (fun _ => 1 / 2) fun _ => 1

/-- The energy. -/
noncomputable def en (m n : ℝ) (x : Fin N → Plane) : ℝ := ∑ i, ∑' j, A.wt j * Gen.V m n ‖x i - A.pt x j‖

/-- The value at the particle to which the index belongs. -/
def ex {E : Type*} [Zero E] (h : Fin N → E) : A.J → E := Sum.elim (fun q => h q.1) fun _ => 0

@[simp] lemma pt_inl (x : Fin N → Plane) (i : Fin N) (k : A.K) : A.pt x (Sum.inl (i, k)) = x i + A.b k := rfl
@[simp] lemma pt_inr (x : Fin N → Plane) (p : A.F) : A.pt x (Sum.inr p) = A.f p := rfl
@[simp] lemma ex_inl {E : Type*} [Zero E] (h : Fin N → E) (i : Fin N) (k : A.K) : A.ex h (Sum.inl (i, k)) = h i := rfl
@[simp] lemma ex_inr {E : Type*} [Zero E] (h : Fin N → E) (p : A.F) : A.ex h (Sum.inr p) = 0 := rfl

lemma wt_nonneg (j : A.J) : 0 ≤ A.wt j := by rcases j with j | j <;> simp [wt]
lemma wt_le (j : A.J) : A.wt j ≤ 1 := by rcases j with j | j <;> simp [wt]; norm_num

lemma pt_add (x w : Fin N → Plane) (j : A.J) : A.pt (x + w) j = A.pt x j + A.ex w j := by
  rcases j with ⟨i, k⟩ | p
  · simp only [pt_inl, ex_inl, Pi.add_apply]; abel
  · simp only [pt_inr, ex_inr, add_zero]

lemma ex_smul (r : ℝ) (w : Fin N → Plane) (j : A.J) : A.ex (r • w) j = r • A.ex w j := by
  rcases j with ⟨i, k⟩ | p
  · simp only [ex_inl, Pi.smul_apply]
  · simp only [ex_inr, smul_zero]

lemma ex_add (w w' : Fin N → Plane) (j : A.J) : A.ex (w + w') j = A.ex w j + A.ex w' j := by
  rcases j with ⟨i, k⟩ | p
  · simp only [ex_inl, Pi.add_apply]
  · simp only [ex_inr, add_zero]

/-- The assumptions on the particles in `R` for given positions `y` of the others: they are separated from all
other points, and their interaction with the configuration is bounded. -/
structure Rl (n ℓ ρ K₁ : ℝ) (R : Finset (Fin N)) (P : R → Fin 2 → ℤ) (y : {i // i ∉ R} → Plane) : Prop where
  sep : ∀ u : R → Plane, (∀ k, |cc ρ P u k| ≤ 1) → ∀ (i : R) (j : A.J), j ≠ Sum.inl (i.1, 0) →
    ℓ / 2 ≤ ‖u i - A.pt (glue R u y) j‖
  dc : ∀ u : R → Plane, (∀ k, |cc ρ P u k| ≤ 1) → ∀ (i : R) (T : Finset A.J),
    ∑ j ∈ T, dcy n (u i - A.pt (glue R u y) j) ≤ K₁

/-- Extension by zero. -/
noncomputable def ez (R : Finset (Fin N)) (w : R → Plane) : Fin N → Plane := glue R w 0

lemma ez_mem {R : Finset (Fin N)} (w : R → Plane) (i : R) : ez R w i = w i := glue_mem w 0 i
lemma ez_not {R : Finset (Fin N)} (w : R → Plane) {i : Fin N} (hi : i ∉ R) : ez R w i = 0 := glue_not w 0 ⟨i, hi⟩

lemma glue_add {R : Finset (Fin N)} (c w : R → Plane) (y : {i // i ∉ R} → Plane) : glue R (c + w) y = glue R c y + ez R w := by
  funext i
  by_cases hi : i ∈ R
  · have h1 := glue_mem (c + w) y ⟨i, hi⟩
    have h2 := glue_mem c y ⟨i, hi⟩
    have h3 := ez_mem w ⟨i, hi⟩
    simp only [Pi.add_apply] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
  · have h1 := glue_not (c + w) y ⟨i, hi⟩
    have h2 := glue_not c y ⟨i, hi⟩
    simp only [Pi.add_apply] at h1 h2 ⊢
    rw [h1, h2, ez_not w hi, add_zero]

lemma ez_smul {R : Finset (Fin N)} (r : ℝ) (w : R → Plane) : ez R (r • w) = r • ez R w := by
  funext i
  by_cases hi : i ∈ R
  · have h1 := ez_mem (r • w) ⟨i, hi⟩
    have h2 := ez_mem w ⟨i, hi⟩
    simp only [Pi.smul_apply] at h1 h2 ⊢
    rw [h1, h2]
  · rw [Pi.smul_apply, ez_not _ hi, ez_not _ hi, smul_zero]

lemma ez_add {R : Finset (Fin N)} (w w' : R → Plane) : ez R (w + w') = ez R w + ez R w' := by
  funext i
  by_cases hi : i ∈ R
  · have h1 := ez_mem (w + w') ⟨i, hi⟩
    have h2 := ez_mem w ⟨i, hi⟩
    have h3 := ez_mem w' ⟨i, hi⟩
    simp only [Pi.add_apply] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
  · rw [Pi.add_apply, ez_not _ hi, ez_not _ hi, ez_not _ hi, add_zero]

variable {A} {n ℓ ρ K₁ : ℝ} {R : Finset (Fin N)} {P : R → Fin 2 → ℤ} {y : {i // i ∉ R} → Plane}

/-- Pairs which are changed are separated. -/
lemma Rl.far (H : A.Rl n ℓ ρ K₁ R P y) {c : R → Plane} (hc : ∀ k, |cc ρ P c k| ≤ 1) {w : R → Plane} {i : Fin N} {j : A.J}
    (hW : ez R w i - A.ex (ez R w) j ≠ 0) : ℓ / 2 ≤ ‖glue R c y i - A.pt (glue R c y) j‖ := by
  by_cases hi : i ∈ R
  · have h := H.sep c hc ⟨i, hi⟩ j fun hj => hW (by rw [hj, ex_inl, sub_self])
    have e := glue_mem c y ⟨i, hi⟩
    simp only at e
    rw [e]; exact h
  · rw [ez_not w hi, zero_sub, neg_ne_zero] at hW
    rcases j with ⟨i', k⟩ | p
    · rw [ex_inl] at hW
      have hi' : i' ∈ R := by by_contra h; exact hW (ez_not w h)
      have hne : (Sum.inl (i, -k) : A.J) ≠ Sum.inl (i', 0) := fun h => hi (by
        have := congrArg Prod.fst (Sum.inl.inj h); simp only at this; rw [this]; exact hi')
      have h := H.sep c hc ⟨i', hi'⟩ _ hne
      have e := glue_mem c y ⟨i', hi'⟩
      simp only at e
      rw [← e, pt_inl, map_neg] at h
      rw [pt_inl, norm_sub_rev]
      refine h.trans (le_of_eq (congrArg _ ?_)); abel
    · exact absurd rfl hW

/-- Sums over pairs with one moving particle. -/
lemma Rl.pairs (hK : 0 ≤ K₁) (H : A.Rl n ℓ ρ K₁ R P y) {c : R → Plane} (hc : ∀ k, |cc ρ P c k| ≤ 1) {h : Fin N → ℝ} (h0 : ∀ i, 0 ≤ h i)
    (hR : ∀ i ∉ R, h i = 0) (hs : ∀ z, Summable fun j => dcy n (z - A.pt (glue R c y) j)) :
    (∀ i, Summable fun j => dcy n (glue R c y i - A.pt (glue R c y) j) * (h i + A.ex h j)) ∧
    ∑ i, ∑' j, dcy n (glue R c y i - A.pt (glue R c y) j) * (h i + A.ex h j) ≤ 2 * K₁ * ∑ i, h i := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, x = glue R c y := ⟨_, rfl⟩
  rw [← hx] at hs ⊢
  have hxR : ∀ i ∈ R, ∀ T : Finset A.J, ∑ j ∈ T, dcy n (x i - A.pt x j) ≤ K₁ := fun i hi T => by
    have := H.dc c hc ⟨i, hi⟩ T
    have e := glue_mem c y ⟨i, hi⟩
    simp only at e
    rw [← e, ← hx] at this; exact this
  have ex0 : ∀ j, 0 ≤ A.ex h j := fun j => by rcases j with ⟨i, k⟩ | p <;> simp [h0]
  have exS : ∀ j, A.ex h j ≤ ∑ i, h i := fun j => by
    rcases j with ⟨i, k⟩ | p
    · rw [ex_inl]; exact Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ i)
    · rw [ex_inr]; exact Finset.sum_nonneg fun i _ => h0 i
  have s1 : ∀ i, Summable fun j => dcy n (x i - A.pt x j) * h i := fun i => (hs (x i)).mul_right _
  have s2 : ∀ i, Summable fun j => dcy n (x i - A.pt x j) * A.ex h j := fun i =>
    Summable.of_nonneg_of_le (fun j => mul_nonneg (dcy_pos _ _).le (ex0 j))
      (fun j => mul_le_mul_of_nonneg_left (exS j) (dcy_pos _ _).le) ((hs (x i)).mul_right (∑ i, h i))
  refine ⟨fun i => ((s1 i).add (s2 i)).congr fun j => by ring, ?_⟩
  have e1 : ∀ i, ∑' j, dcy n (x i - A.pt x j) * (h i + A.ex h j) =
      (∑' j, dcy n (x i - A.pt x j)) * h i + ∑' j, dcy n (x i - A.pt x j) * A.ex h j := fun i => by
    rw [← tsum_mul_right, ← (s1 i).tsum_add (s2 i)]
    exact tsum_congr fun j => by ring
  simp_rw [e1]
  rw [Finset.sum_add_distrib, two_mul, add_mul]
  refine add_le_add ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ R
    · refine mul_le_mul_of_nonneg_right ?_ (h0 i)
      exact Real.tsum_le_of_sum_le (fun j => (dcy_pos _ _).le) fun T => hxR i hi T
    · rw [hR i hi, mul_zero, mul_zero]
  · rw [← Summable.tsum_finsetSum fun i _ => s2 i]
    refine Real.tsum_le_of_sum_le (fun j => Finset.sum_nonneg fun i _ => mul_nonneg (dcy_pos _ _).le (ex0 j)) fun T => ?_
    -- enlarge the set of indices to a product
    obtain ⟨Kf, hKf⟩ : ∃ Kf : Finset A.K, Kf = T.biUnion fun j => Sum.elim (fun q => {q.2}) (fun _ => ∅) j := ⟨_, rfl⟩
    obtain ⟨Ff, hFf⟩ : ∃ Ff : Finset A.F, Ff = T.biUnion fun j => Sum.elim (fun _ => ∅) (fun p => {p}) j := ⟨_, rfl⟩
    have hT : T ⊆ (Finset.univ ×ˢ Kf).disjSum Ff := fun j hj => by
      rcases j with ⟨i, k⟩ | p
      · refine Finset.inl_mem_disjSum.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩)
        rw [hKf]; exact Finset.mem_biUnion.mpr ⟨_, hj, by simp⟩
      · refine Finset.inr_mem_disjSum.mpr ?_
        rw [hFf]; exact Finset.mem_biUnion.mpr ⟨_, hj, by simp⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hT fun j _ _ =>
      Finset.sum_nonneg fun i _ => mul_nonneg (dcy_pos _ _).le (ex0 j)).trans ?_
    rw [Finset.sum_disjSum, Finset.sum_product]
    simp only [ex_inl, ex_inr, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i' _ => ?_
    by_cases hi' : i' ∈ R
    · simp only [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (h0 i')
      have h1 := hxR i' hi' ((Finset.univ ×ˢ Kf.map (Equiv.neg A.K).toEmbedding).map Function.Embedding.inl)
      rw [Finset.sum_map, Finset.sum_product_right, Finset.sum_map] at h1
      refine le_trans (le_of_eq ?_) h1
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      simp only [Function.Embedding.inl_apply, pt_inl, Equiv.coe_toEmbedding, Equiv.neg_apply, map_neg]
      rw [dcy_sub_comm]
      congr 1; abel
    · simp only [hR i' hi', mul_zero, Finset.sum_const_zero, le_refl]

end Sys

/-! ### The energy -/

section
variable {m n : ℝ} (hn : 2 < n) (hm : n < m)
include hn hm

/-- Summability of the potential. -/
lemma summable_V_of_dcy {J : Type*} {v : J → Plane} (hs : Summable fun j => dcy n (v j)) :
    Summable fun j => Gen.V m n ‖v j‖ := by
  obtain ⟨D, hD, hV⟩ := SPair.abs_V_le hn hm (show (0 : ℝ) < 1 by norm_num)
  have h2 : (0 : ℝ) < 2 ^ (-n) := by positivity
  have hfin : ∀ᶠ j in cofinite, 1 ≤ ‖v j‖ := by
    filter_upwards [hs.tendsto_cofinite_zero.eventually (gt_mem_nhds h2)] with j hj
    by_contra hc
    push Not at hc
    refine absurd hj (not_lt.mpr ?_)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  refine Summable.of_norm_bounded_eventually (hs.mul_left D) ?_
  filter_upwards [hfin] with j hj
  rw [Real.norm_eq_abs]; exact hV _ hj

end

namespace Sys

/-- `‖w‖ ≤ 3 ρ` if the coordinates are at most `2 ρ`. -/
lemma norm_le_of_coord {ρ : ℝ} (hρ : 0 ≤ ρ) {w : Plane} (h : ∀ a, |w a| ≤ 2 * ρ) : ‖w‖ ≤ 3 * ρ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_two]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (h 0) 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (h 1) 2
  rw [sq_abs] at h1 h2
  nlinarith [sq_nonneg ρ]

variable {m n : ℝ} (hn : 2 < n) (hm : n < m)
include hn hm

/-- **The second difference of the energy.** -/
theorem second_diff {ℓ K₁ : ℝ} (hℓ : 0 < ℓ) (hK : 0 ≤ K₁) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} (A : Sys N) {ρ : ℝ} (_ : 0 < ρ)
    (_ : ρ ≤ ℓ / 200) (R : Finset (Fin N)) (P : R → Fin 2 → ℤ) (y : {i // i ∉ R} → Plane), A.Rl n ℓ ρ K₁ R P y →
    (∀ x z, Summable fun j => dcy n (z - A.pt x j)) → ∀ c, (∀ k, |cc ρ P c k| ≤ 1) → ∃ L : (R → Plane) →ₗ[ℝ] ℝ,
    (∀ w : R → Plane, (∀ k : R × Fin 2, |w k.1 k.2| ≤ 2 * ρ) → L w ≤ C * N * ρ) ∧
    ∀ (w : R → Plane) (ε p q : ℝ), PQ ε p q → (∀ k : R × Fin 2, |w k.1 k.2| ≤ 2 * ρ) →
      (p ^ 2 * A.en m n (glue R (c + p⁻¹ • w) y) + q ^ 2 * A.en m n (glue R (c + q⁻¹ • w) y)) / 2 - A.en m n (glue R (c + w) y) ≤
        -((1 - (p + q) / 2) * L w) + ε ^ 2 * (C * ρ) * ∑ i, ‖w i‖ ^ 2 := by
  have hδ : 0 < ℓ / 2 := by positivity
  obtain ⟨C₁, hC₁, hL⟩ := LV_bound hn hm hδ
  obtain ⟨C₂, hC₂, hV⟩ := V_dil hn hm hδ
  refine ⟨C₁ * (2 * K₁) * 3 + C₂ * 4 * (2 * K₁) * 3, by positivity, fun {N} A {ρ} hρ hρℓ R P y H hs c hc => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, x = glue R c y := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Fin N → A.J → Plane, M = fun i j => x i - A.pt x j := ⟨_, rfl⟩
  have hsM : ∀ i, Summable fun j => dcy n (M i j) := fun i => by rw [hM]; exact hs x (x i)
  -- the bound for the linear terms
  have lb : ∀ (w : R → Plane) i j, |A.wt j * LV m n (M i j) (ez R w i - A.ex (ez R w) j)| ≤
      C₁ * (dcy n (M i j) * (‖ez R w i‖ + A.ex (fun i => ‖ez R w i‖) j)) := fun w i j => by
    have e1 : ‖A.ex (ez R w) j‖ = A.ex (fun i => ‖ez R w i‖) j := by rcases j with ⟨i, k⟩ | p <;> simp
    rw [abs_mul, abs_of_nonneg (A.wt_nonneg j)]
    by_cases hW : ez R w i - A.ex (ez R w) j = 0
    · rw [hW, LV_zero, abs_zero, mul_zero, ← e1]
      have := (dcy_pos n (M i j)).le
      positivity
    · have h1 : ℓ / 2 ≤ ‖M i j‖ := by rw [hM, hx]; exact H.far hc hW
      refine (mul_le_of_le_one_left (abs_nonneg _) (A.wt_le j)).trans ((hL _ _ h1).trans ?_)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (dcy_pos _ _).le) hC₁
      rw [← e1]; exact norm_sub_le _ _
  have nz : ∀ w : R → Plane, ∀ i ∉ R, ‖ez R w i‖ = 0 := fun w i hi => by rw [ez_not w hi, norm_zero]
  have pr := fun w : R → Plane => H.pairs hK hc (h := fun i => ‖ez R w i‖) (fun i => norm_nonneg _) (nz w) (hs _)
  rw [← hx] at pr
  have pr' : ∀ w : R → Plane, (∀ i, Summable fun j => dcy n (M i j) * (‖ez R w i‖ + A.ex (fun i => ‖ez R w i‖) j)) ∧
      ∑ i, ∑' j, dcy n (M i j) * (‖ez R w i‖ + A.ex (fun i => ‖ez R w i‖) j) ≤ 2 * K₁ * ∑ i, ‖ez R w i‖ := fun w => by
    rw [hM]; exact pr w
  have sL : ∀ w : R → Plane, ∀ i, Summable fun j => A.wt j * LV m n (M i j) (ez R w i - A.ex (ez R w) j) := fun w i =>
    Summable.of_norm_bounded (((pr' w).1 i).mul_left C₁) fun j => by rw [Real.norm_eq_abs]; exact lb w i j
  have sumR : ∀ (g : Plane → ℝ), g 0 = 0 → ∀ w : R → Plane, ∑ i, g (ez R w i) = ∑ i : R, g (w i) := fun g hg w => by
    rw [← Finset.sum_subset (Finset.subset_univ R) fun i _ hi => by rw [ez_not w hi, hg], ← Finset.sum_coe_sort R]
    exact Finset.sum_congr rfl fun i _ => by rw [ez_mem]
  -- the linear map
  refine ⟨{ toFun := fun w => ∑ i, ∑' j, A.wt j * LV m n (M i j) (ez R w i - A.ex (ez R w) j)
            map_add' := fun w w' => ?_
            map_smul' := fun r w => ?_ }, fun w hw => ?_, fun w ε p q h hw => ?_⟩
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (sL w i).tsum_add (sL w' i)]
    refine tsum_congr fun j => ?_
    rw [ez_add, ex_add, Pi.add_apply, add_sub_add_comm, LV_add]; ring
  · rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [ez_smul, ex_smul, Pi.smul_apply, ← smul_sub, LV_smul]; ring
  · -- the bound
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have h1 : ∑ i, ∑' j, A.wt j * LV m n (M i j) (ez R w i - A.ex (ez R w) j) ≤
        C₁ * ∑ i, ∑' j, dcy n (M i j) * (‖ez R w i‖ + A.ex (fun i => ‖ez R w i‖) j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← tsum_mul_left]
      exact (sL w i).tsum_le_tsum (fun j => (le_abs_self _).trans (lb w i j)) (((pr' w).1 i).mul_left C₁)
    have h2 : ∑ i, ‖ez R w i‖ ≤ N * (3 * ρ) := by
      refine (Finset.sum_le_card_nsmul _ _ (3 * ρ) fun i _ => ?_).trans (le_of_eq (by simp))
      by_cases hi : i ∈ R
      · have e := ez_mem w ⟨i, hi⟩
        simp only at e
        rw [e]; exact norm_le_of_coord hρ.le fun a => hw (⟨i, hi⟩, a)
      · rw [ez_not w hi, norm_zero]; positivity
    have h3 := mul_le_mul_of_nonneg_left ((pr' w).2.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hC₁
    refine h1.trans (h3.trans ?_)
    have h4 : 0 ≤ C₂ * 4 * (2 * K₁) * 3 * N * ρ := by positivity
    linarith
  · -- the second difference
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hε := h.e0
    have hwn : ∀ i, ‖ez R w i‖ ≤ 3 * ρ := fun i => by
      by_cases hi : i ∈ R
      · have e := ez_mem w ⟨i, hi⟩
        simp only at e
        rw [e]; exact norm_le_of_coord hρ.le fun a => hw (⟨i, hi⟩, a)
      · rw [ez_not w hi, norm_zero]; positivity
    -- the energy after a dilation
    have en_eq : ∀ r : ℝ, A.en m n (glue R (c + r • w) y) =
        ∑ i, ∑' j, A.wt j * Gen.V m n ‖M i j + r • (ez R w i - A.ex (ez R w) j)‖ := fun r => by
      unfold en
      refine Finset.sum_congr rfl fun i _ => tsum_congr fun j => ?_
      rw [glue_add, ← hx, pt_add, ez_smul, ex_smul, hM, Pi.add_apply, Pi.smul_apply]
      congr 3
      dsimp only
      rw [smul_sub]; abel
    have sV : ∀ r : ℝ, ∀ i, Summable fun j => A.wt j * Gen.V m n ‖M i j + r • (ez R w i - A.ex (ez R w) j)‖ := fun r i => by
      have h1 := summable_V_of_dcy hn hm (hs (x + r • ez R w) ((x + r • ez R w) i))
      have h2 : Summable fun j => Gen.V m n ‖M i j + r • (ez R w i - A.ex (ez R w) j)‖ := h1.congr fun j => by
        rw [pt_add, ex_smul, hM, Pi.add_apply, Pi.smul_apply]
        congr 2
        dsimp only
        rw [smul_sub]; abel
      refine Summable.of_norm_bounded h2.norm fun j => ?_
      rw [norm_mul, Real.norm_of_nonneg (A.wt_nonneg j)]
      exact mul_le_of_le_one_left (norm_nonneg _) (A.wt_le j)
    have pr3 := H.pairs hK hc (h := fun i => ‖ez R w i‖ ^ 3) (fun i => by positivity) (fun i hi => by simp only [nz w i hi]; norm_num) (hs _)
    rw [← hx] at pr3
    have pr3' : (∀ i, Summable fun j => dcy n (M i j) * (‖ez R w i‖ ^ 3 + A.ex (fun i => ‖ez R w i‖ ^ 3) j)) ∧
        ∑ i, ∑' j, dcy n (M i j) * (‖ez R w i‖ ^ 3 + A.ex (fun i => ‖ez R w i‖ ^ 3) j) ≤ 2 * K₁ * ∑ i, ‖ez R w i‖ ^ 3 := by
      rw [hM]; exact pr3
    -- one pair
    have one : ∀ i j, (p ^ 2 * (A.wt j * Gen.V m n ‖M i j + p⁻¹ • (ez R w i - A.ex (ez R w) j)‖) +
        q ^ 2 * (A.wt j * Gen.V m n ‖M i j + q⁻¹ • (ez R w i - A.ex (ez R w) j)‖)) / 2 -
        A.wt j * Gen.V m n ‖M i j + (1 : ℝ) • (ez R w i - A.ex (ez R w) j)‖ ≤
        -(1 - (p + q) / 2) * (A.wt j * LV m n (M i j) (ez R w i - A.ex (ez R w) j)) +
          C₂ * ε ^ 2 * 4 * (dcy n (M i j) * (‖ez R w i‖ ^ 3 + A.ex (fun i => ‖ez R w i‖ ^ 3) j)) := fun i j => by
      obtain ⟨W, hW⟩ : ∃ W, W = ez R w i - A.ex (ez R w) j := ⟨_, rfl⟩
      have ex3 : ‖A.ex (ez R w) j‖ ^ 3 = A.ex (fun i => ‖ez R w i‖ ^ 3) j := by rcases j with ⟨i, k⟩ | p <;> simp
      have dp := (dcy_pos n (M i j)).le
      rw [← hW, ← ex3]
      by_cases hW0 : W = 0
      · rw [hW0, LV_zero]
        simp only [smul_zero, add_zero, mul_zero]
        have e1 : (p ^ 2 * (A.wt j * Gen.V m n ‖M i j‖) + q ^ 2 * (A.wt j * Gen.V m n ‖M i j‖)) / 2 - A.wt j * Gen.V m n ‖M i j‖ = 0 := by
          rw [h.hp, h.hq]; ring
        rw [e1, zero_add]; positivity
      · have h1 : ℓ / 2 ≤ ‖M i j‖ := by rw [hM, hx]; exact H.far hc (by rw [← hW]; exact hW0)
        have h2 : ‖A.ex (ez R w) j‖ ≤ 3 * ρ := by
          rcases j with ⟨i', k⟩ | p
          · rw [ex_inl]; exact hwn i'
          · rw [ex_inr, norm_zero]; positivity
        have h3 : ‖W‖ ≤ ℓ / 2 / 16 := by
          rw [hW]; refine (norm_sub_le _ _).trans ?_
          linarith [hwn i]
        have h4 := (abs_le.mp (hV (M i j) W h1 h3 ε p q h)).2
        have h5 : ‖W‖ ^ 3 ≤ 4 * (‖ez R w i‖ ^ 3 + ‖A.ex (ez R w) j‖ ^ 3) := by
          have h6 : ‖W‖ ≤ ‖ez R w i‖ + ‖A.ex (ez R w) j‖ := by rw [hW]; exact norm_sub_le _ _
          refine (pow_le_pow_left₀ (norm_nonneg _) h6 3).trans ?_
          have a0 := norm_nonneg (ez R w i)
          have b0 := norm_nonneg (A.ex (ez R w) j)
          nlinarith [mul_nonneg (add_nonneg a0 b0) (sq_nonneg (‖ez R w i‖ - ‖A.ex (ez R w) j‖))]
        have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ C₂ * ε ^ 2 * dcy n (M i j) by positivity)
        have h8 : 0 ≤ C₂ * ε ^ 2 * dcy n (M i j) * (4 * (‖ez R w i‖ ^ 3 + ‖A.ex (ez R w) j‖ ^ 3)) := by positivity
        have h9 := mul_le_mul_of_nonneg_left (h4.trans h7) (A.wt_nonneg j)
        have h10 := mul_le_of_le_one_left h8 (A.wt_le j)
        rw [one_smul]
        linarith
    -- sum over the pairs
    have en1 := en_eq 1
    rw [one_smul] at en1
    rw [en1, en_eq, en_eq]
    have sR : ∀ i, Summable fun j => -(1 - (p + q) / 2) * (A.wt j * LV m n (M i j) (ez R w i - A.ex (ez R w) j)) +
        C₂ * ε ^ 2 * 4 * (dcy n (M i j) * (‖ez R w i‖ ^ 3 + A.ex (fun i => ‖ez R w i‖ ^ 3) j)) := fun i =>
      ((sL w i).mul_left _).add ((pr3'.1 i).mul_left _)
    have sum1 : ∀ i, (p ^ 2 * (∑' j, A.wt j * Gen.V m n ‖M i j + p⁻¹ • (ez R w i - A.ex (ez R w) j)‖) +
        q ^ 2 * (∑' j, A.wt j * Gen.V m n ‖M i j + q⁻¹ • (ez R w i - A.ex (ez R w) j)‖)) / 2 -
        ∑' j, A.wt j * Gen.V m n ‖M i j + (1 : ℝ) • (ez R w i - A.ex (ez R w) j)‖ ≤
        -(1 - (p + q) / 2) * (∑' j, A.wt j * LV m n (M i j) (ez R w i - A.ex (ez R w) j)) +
          C₂ * ε ^ 2 * 4 * (∑' j, dcy n (M i j) * (‖ez R w i‖ ^ 3 + A.ex (fun i => ‖ez R w i‖ ^ 3) j)) := fun i => by
      rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
        ← ((sL w i).mul_left _).tsum_add ((pr3'.1 i).mul_left _),
        ← ((sV _ i).mul_left _).tsum_add ((sV _ i).mul_left _), ← tsum_div_const,
        ← ((((sV _ i).mul_left _).add ((sV _ i).mul_left _)).div_const 2).tsum_sub (sV 1 i)]
      exact ((((sV _ i).mul_left _).add ((sV _ i).mul_left _)).div_const 2 |>.sub (sV 1 i)).tsum_le_tsum (one i) (sR i)
    have sum2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => sum1 i
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum] at sum2
    refine sum2.trans ?_
    have t1 := mul_le_mul_of_nonneg_left pr3'.2 (show 0 ≤ C₂ * ε ^ 2 * 4 by positivity)
    have t2 : ∑ i, ‖ez R w i‖ ^ 3 ≤ 3 * ρ * ∑ i, ‖w i‖ ^ 2 := by
      rw [← sumR (fun v => ‖v‖ ^ 2) (by simp) w, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_right (hwn i) (sq_nonneg ‖ez R w i‖)
      refine le_trans (le_of_eq (by ring)) this
    have t3 := mul_le_mul_of_nonneg_left t2 (show 0 ≤ C₂ * ε ^ 2 * 4 * (2 * K₁) by positivity)
    have t4 : 0 ≤ ε ^ 2 * (C₁ * (2 * K₁) * 3 * ρ) * ∑ i, ‖w i‖ ^ 2 := by positivity
    linarith

end Sys

end LJ.Low