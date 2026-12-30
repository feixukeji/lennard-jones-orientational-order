import LJLow.Vor

/-!
# Regions with a short boundary

`Rim D J`: the frontier of `D` is covered by the unit balls about the points of the finite set `J`.  Then the
number of lattice sites, and of grid squares, near the frontier is at most a constant times `#J`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ LowStatement

/-- The frontier of `D` is covered by the unit balls about the points of `J`. -/
def Rim (D : Set Plane) (J : Finset Plane) : Prop := ∀ z ∈ frontier D, ∃ c ∈ J, ‖z - c‖ ≤ 1

/-- A segment which leaves `D` meets the frontier. -/
lemma exists_frontier {D : Set Plane} {x y : Plane} (hx : x ∈ D) (hy : y ∉ D) : ∃ z ∈ frontier D, ‖x - z‖ ≤ ‖x - y‖ := by
  have h1 : IsPreconnected (segment ℝ x y) := (convex_segment x y).isPreconnected
  obtain ⟨z, hz, hzf⟩ : ∃ z ∈ segment ℝ x y, z ∈ frontier D := by
    by_contra hc
    push Not at hc
    have h2 : ∀ z ∈ segment ℝ x y, z ∈ closure D → z ∈ interior D := fun z hz hzc => by
      by_contra h; exact hc z hz ⟨hzc, h⟩
    obtain ⟨z, -, h3, h4⟩ := h1 (interior D) (closure D)ᶜ isOpen_interior isClosed_closure.isOpen_compl
      (fun z hz => by
        by_cases h : z ∈ closure D
        · exact Or.inl (h2 z hz h)
        · exact Or.inr h)
      ⟨x, left_mem_segment ℝ x y, h2 x (left_mem_segment ℝ x y) (subset_closure hx)⟩
      ⟨y, right_mem_segment ℝ x y, fun h => hy (interior_subset (h2 y (right_mem_segment ℝ x y) h))⟩
    exact h4 (interior_subset_closure h3)
  refine ⟨z, hzf, ?_⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have e : x - (a • x + b • y) = b • (x - y) := by
    have : a = 1 - b := by linarith
    subst this; module
  rw [e, norm_smul, Real.norm_of_nonneg hb]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

lemma Rim.near {D : Set Plane} {J : Finset Plane} (h : Rim D J) {x y : Plane} (hx : x ∈ D) (hy : y ∉ D) :
    ∃ c ∈ J, ‖x - c‖ ≤ ‖x - y‖ + 1 := by
  obtain ⟨z, hz, h1⟩ := exists_frontier hx hy
  obtain ⟨c, hc, h2⟩ := h z hz
  exact ⟨c, hc, (norm_sub_le_norm_sub_add_norm_sub x z c).trans (add_le_add h1 h2)⟩

/-- The number of sites in a ball. -/
lemma exists_count {ℓ : ℝ} (hℓ : 0 < ℓ) {R : ℝ} (hR : 0 ≤ R) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : Plane) (A : Finset Site),
    (∀ p ∈ A, ‖c - triPoint ℓ p‖ ≤ R) → (A.card : ℝ) ≤ K := by
  obtain ⟨K, hK, h⟩ := exists_dcy_bound hℓ (show (2 : ℝ) < 3 by norm_num)
  have h0 : (0 : ℝ) < (1 + R) ^ (-3 : ℝ) := by positivity
  refine ⟨K / (1 + R) ^ (-3 : ℝ), by positivity, fun c A hA => ?_⟩
  rw [le_div_iff₀ h0, ← nsmul_eq_mul]
  calc A.card • (1 + R) ^ (-3 : ℝ) ≤ ∑ p ∈ A, dcy 3 (c - triPoint ℓ p) :=
        Finset.card_nsmul_le_sum _ _ _ fun p hp =>
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hA p hp]) (by norm_num)
    _ ≤ ∑' p, dcy 3 (c - triPoint ℓ p) :=
        (summable_dcy hℓ (by norm_num) c).sum_le_tsum _ fun _ _ => (dcy_pos _ _).le
    _ ≤ K := h c

/-- Counting sites near the rim. -/
lemma count_rim {ℓ : ℝ} (hℓ : 0 < ℓ) {R : ℝ} (hR : 0 ≤ R) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (J : Finset Plane) (A : Finset Site),
    (∀ p ∈ A, ∃ c ∈ J, ‖triPoint ℓ p - c‖ ≤ R) → (A.card : ℝ) ≤ K * J.card := by
  classical
  obtain ⟨K, hK, h⟩ := exists_count hℓ hR
  refine ⟨K, hK, fun J A hA => ?_⟩
  have h1 : A ⊆ J.biUnion fun c => A.filter fun p => ‖triPoint ℓ p - c‖ ≤ R := fun p hp => by
    obtain ⟨c, hc, h2⟩ := hA p hp
    exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨hp, h2⟩⟩
  calc (A.card : ℝ) ≤ ∑ c ∈ J, ((A.filter fun p => ‖triPoint ℓ p - c‖ ≤ R).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card h1).trans Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ J, K := Finset.sum_le_sum fun c _ => h c _ fun p hp => by
        rw [norm_sub_rev]; exact (Finset.mem_filter.mp hp).2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- The sites in a region with a short boundary. -/
lemma bdr_rim {ℓ : ℝ} (hℓ : 0 < ℓ) {r : ℝ} (hr : 0 ≤ r) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (D : Set Plane) (J : Finset Plane), Rim D J →
    ∀ S : Finset Site, (∀ p, p ∈ S ↔ triPoint ℓ p ∈ D) → ((bdr ℓ r S).card : ℝ) ≤ K * J.card := by
  classical
  obtain ⟨K, hK, h⟩ := count_rim hℓ (show 0 ≤ r + 1 by linarith)
  refine ⟨K, hK, fun D J hJ S hS => h J _ fun p hp => ?_⟩
  obtain ⟨h1, q, hq, h2⟩ := Finset.mem_filter.mp hp
  obtain ⟨c, hc, h3⟩ := hJ.near ((hS p).mp h1) fun h => hq ((hS q).mpr h)
  exact ⟨c, hc, h3.trans (by linarith)⟩

/-- The grid squares at the boundary. -/
lemma bsq_rim {M : ℝ} (hM : 0 < M) (D : Set Plane) (J : Finset Plane) (hJ : Rim D J) :
    bsq D M ≤ J.card * (⌈2 * (3 / 2 * M + 1) / M⌉₊ + 2) ^ 2 := by
  refine bsq_le hM J id (by positivity) fun z hz => ?_
  obtain ⟨⟨x, hx, hxD⟩, h2⟩ := hz
  obtain ⟨y, hy, hyD⟩ := Set.not_subset.mp h2
  obtain ⟨c, hc, h3⟩ := hJ.near hxD hyD
  exact ⟨c, hc, x, hx, mem_closedBall_iff_norm.mpr (h3.trans (by linarith [gsq_diam hM hx hy]))⟩

/-! ### Parallelograms -/

/-- The centres of unit balls which cover a segment. -/
lemma cover_segment (x g : Plane) : ∃ J : Finset Plane, (J.card : ℝ) ≤ ‖g‖ + 2 ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ c ∈ J, ‖x + t • g - c‖ ≤ 1 := by
  classical
  set N := ⌈‖g‖⌉₊ with hN
  have h1 : ‖g‖ ≤ N := Nat.le_ceil _
  refine ⟨(Finset.range (N + 1)).image fun k : ℕ => x + ((k : ℝ) / N) • g, ?_, fun t ht => ?_⟩
  · have h2 := Nat.ceil_lt_add_one (norm_nonneg g)
    have h3 : (((Finset.range (N + 1)).image fun k : ℕ => x + ((k : ℝ) / N) • g).card : ℝ) ≤ (N + 1 : ℕ) := by
      exact_mod_cast Finset.card_image_le.trans (Finset.card_range _).le
    push_cast at h3; linarith
  · by_cases hN0 : N = 0
    · have hg : ‖g‖ = 0 := le_antisymm (by rw [hN0] at h1; simpa using h1) (norm_nonneg _)
      rw [norm_eq_zero.mp hg]
      exact ⟨x, Finset.mem_image.mpr ⟨0, by simp, by simp⟩, by simp⟩
    · have hN1 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
      set k := ⌊t * N⌋₊ with hk
      have h2 := Nat.floor_le (mul_nonneg ht.1 hN1.le)
      have h3 := Nat.lt_floor_add_one (t * N)
      have hkN : k ≤ N := by
        have : (k : ℝ) ≤ N := h2.trans (mul_le_of_le_one_left hN1.le ht.2)
        exact_mod_cast this
      refine ⟨x + ((k : ℝ) / N) • g, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
      rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
      have h4 : t - k / N = (t * N - k) / N := by field_simp
      rw [h4, abs_div, abs_of_pos hN1, abs_of_nonneg (by linarith)]
      calc (t * N - k) / N * ‖g‖ ≤ 1 / N * N := by
            refine mul_le_mul ?_ h1 (norm_nonneg _) (by positivity)
            exact div_le_div_of_nonneg_right (by linarith) hN1.le
        _ = 1 := by field_simp

/-- The half-open parallelogram. -/
def pgram (g h : Plane) : Set Plane := {z | ∃ s t : ℝ, s ∈ Ico (0 : ℝ) 1 ∧ t ∈ Ico (0 : ℝ) 1 ∧ z = s • g + t • h}

lemma pgram_rim {g h : Plane} (hi : LinearIndependent ℝ ![g, h]) :
    ∃ J : Finset Plane, (J.card : ℝ) ≤ 2 * (‖g‖ + ‖h‖) + 8 ∧ Rim (pgram g h) J := by
  classical
  let B : Module.Basis (Fin 2) ℝ Plane := basisOfLinearIndependentOfCardEqFinrank hi (by simp)
  have hB : ⇑B = ![g, h] := coe_basisOfLinearIndependentOfCardEqFinrank hi _
  let e : Plane ≃L[ℝ] (Fin 2 → ℝ) := B.equivFun.toContinuousLinearEquiv
  have he : ∀ z, z = e z 0 • g + e z 1 • h := fun z => by
    have h1 := B.sum_equivFun z
    rw [Fin.sum_univ_two, hB] at h1
    exact h1.symm
  have he' : ∀ s t : ℝ, e (s • g + t • h) = ![s, t] := fun s t => by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    have h1 := B.equivFun_symm_apply ![s, t]
    rw [Fin.sum_univ_two, hB] at h1
    exact h1.symm
  have hP : pgram g h = e ⁻¹' (univ.pi fun _ => Ico (0 : ℝ) 1) := by
    ext z
    constructor
    · rintro ⟨s, t, hs, ht, rfl⟩
      rw [mem_preimage, he']
      intro i _
      fin_cases i
      · exact hs
      · exact ht
    · intro hz
      exact ⟨e z 0, e z 1, hz 0 (mem_univ _), hz 1 (mem_univ _), he z⟩
  obtain ⟨J₁, c₁, h₁⟩ := cover_segment 0 g
  obtain ⟨J₂, c₂, h₂⟩ := cover_segment h g
  obtain ⟨J₃, c₃, h₃⟩ := cover_segment 0 h
  obtain ⟨J₄, c₄, h₄⟩ := cover_segment g h
  refine ⟨J₁ ∪ J₂ ∪ (J₃ ∪ J₄), ?_, fun z hz => ?_⟩
  · have : ((J₁ ∪ J₂ ∪ (J₃ ∪ J₄)).card : ℝ) ≤ J₁.card + J₂.card + (J₃.card + J₄.card) := by
      exact_mod_cast (Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _))
    linarith
  · have h5 : e z ∈ frontier (univ.pi fun _ : Fin 2 => Ico (0 : ℝ) 1) := by
      have h9 := e.toHomeomorph.preimage_frontier (univ.pi fun _ : Fin 2 => Ico (0 : ℝ) 1)
      rw [hP] at hz
      exact h9.symm.subset hz
    rw [frontier, closure_pi_set, interior_pi_set finite_univ] at h5
    simp only [closure_Ico (zero_ne_one' ℝ), interior_Ico] at h5
    have h6 : ∀ i, e z i ∈ Icc (0 : ℝ) 1 := fun i => h5.1 i (mem_univ _)
    have h7 : ∃ i, e z i = 0 ∨ e z i = 1 := by
      by_contra hc
      push Not at hc
      exact h5.2 fun i _ => ⟨lt_of_le_of_ne (h6 i).1 (hc i).1.symm, lt_of_le_of_ne (h6 i).2 (hc i).2⟩
    obtain ⟨i, hi⟩ := h7
    have hz' := he z
    fin_cases i
    · rcases hi with hi | hi
      · obtain ⟨c, hc, h8⟩ := h₃ _ (h6 1)
        refine ⟨c, by simp [hc], ?_⟩
        have : e z 0 = 0 := hi
        rw [this, zero_smul] at hz'
        rw [hz']; exact h8
      · obtain ⟨c, hc, h8⟩ := h₄ _ (h6 1)
        refine ⟨c, by simp [hc], ?_⟩
        have : e z 0 = 1 := hi
        rw [this, one_smul] at hz'
        rw [hz']; exact h8
    · rcases hi with hi | hi
      · obtain ⟨c, hc, h8⟩ := h₁ _ (h6 0)
        refine ⟨c, by simp [hc], ?_⟩
        have : e z 1 = 0 := hi
        rw [this, zero_smul, add_comm] at hz'
        rw [hz']; exact h8
      · obtain ⟨c, hc, h8⟩ := h₂ _ (h6 0)
        refine ⟨c, by simp [hc], ?_⟩
        have : e z 1 = 1 := hi
        rw [this, one_smul, add_comm] at hz'
        rw [hz']; exact h8

end LJ.Low