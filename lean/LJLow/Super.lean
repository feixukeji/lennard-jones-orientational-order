import LJLow.Cint

/-!
# Lower bounds for integrals over finite configurations

If `F X ≥ F₁ (X ∩ D₁) F₂ (X ∩ D₂)` for `X ⊆ D₁ ∪ D₂`, the integral of `F` over the finite subsets of a set `D ⊇ D₁ ∪ D₂` is at
least the product of the integrals of `F₁` and `F₂`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ

/-- For lower integrals `∫ f · ∫ g ≤ ∬ f g` needs no measurability. -/
lemma lintegral_mul_le_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite ν]
    (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) : (∫⁻ x, f x ∂μ) * ∫⁻ y, g y ∂ν ≤ ∫⁻ z, f z.1 * g z.2 ∂(μ.prod ν) := by
  obtain ⟨f', hf'm, hf', hf⟩ := exists_measurable_le_lintegral_eq μ f
  obtain ⟨g', hg'm, hg', hg⟩ := exists_measurable_le_lintegral_eq ν g
  rw [hf, hg, ← lintegral_prod_mul hf'm.aemeasurable hg'm.aemeasurable]
  exact lintegral_mono fun z => mul_le_mul' (hf' z.1) (hg' z.2)

/-- `F` gives measurable functions of the labelled configurations. -/
def MeasF (F : Finset Plane → ℝ≥0∞) : Prop := ∀ (κ : Type) [Fintype κ], AEMeasurable fun x : κ → Plane => F (im x)

lemma lintegral_split_ge {κ : Type} [Fintype κ] [DecidableEq κ] (s : Finset κ) {G : (s → Plane) → ℝ≥0∞}
    {H : ({i // i ∉ s} → Plane) → ℝ≥0∞} (A : Set (s → Plane)) (B : Set ({i // i ∉ s} → Plane)) :
    (∫⁻ z in A, G z) * ∫⁻ z in B, H z ≤ ∫⁻ x in {x : κ → Plane | (fun i : s => x i) ∈ A ∧ (fun i : {i // i ∉ s} => x i) ∈ B},
      G (fun i => x i) * H (fun i => x i) := by
  have h := volume_preserving_piEquivPiSubtypeProd (fun _ : κ => Plane) (fun i => i ∈ s)
  have h1 := h.setLIntegral_comp_preimage_emb
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => Plane) (fun i => i ∈ s)).measurableEmbedding
    (fun z => G z.1 * H z.2) (A ×ˢ B)
  have h2 : (∫⁻ z in A, G z) * ∫⁻ z in B, H z ≤ ∫⁻ z in A ×ˢ B, G z.1 * H z.2 ∂(volume.prod volume) := by
    rw [← Measure.prod_restrict]
    exact lintegral_mul_le_prod G H
  refine h2.trans (le_of_eq ?_)
  rw [Measure.volume_eq_prod] at h1
  refine Eq.symm ?_
  convert h1 <;> rfl

lemma cT_union_ge {k : ℕ} {D D₁ D₂ : Set Plane} (h₁ : MeasurableSet D₁) (h₂ : MeasurableSet D₂) (hD₁ : D₁ ⊆ D) (hD₂ : D₂ ⊆ D)
    (hd : Disjoint D₁ D₂) {F F₁ F₂ : Finset Plane → ℝ≥0∞}
    [DecidablePred (· ∈ D₁)] [DecidablePred (· ∈ D₂)]
    (hF : ∀ X : Finset Plane, (X : Set Plane) ⊆ D₁ ∪ D₂ → F₁ (X.filter (· ∈ D₁)) * F₂ (X.filter (· ∈ D₂)) ≤ F X) :
    ∑ s : Finset (Fin k), cT (Fin s.card) D₁ F₁ * cT (Fin (k - s.card)) D₂ F₂ ≤ cT (Fin k) D F := by
  unfold cT
  set A : Finset (Fin k) → Set (Fin k → Plane) := fun s =>
    {x | (fun i : s => x i) ∈ {z : s → Plane | ∀ i, z i ∈ D₁} ∧
      (fun i : {i // i ∉ s} => x i) ∈ {z : {i // i ∉ s} → Plane | ∀ i, z i ∈ D₂}} with hA
  have hdis : ∀ z, z ∈ D₁ → z ∈ D₂ → False := fun z a b => Set.disjoint_left.mp hd a b
  have hAu : ∀ s, ∀ x ∈ A s, ∀ i, x i ∈ D₁ ∪ D₂ := fun s x hx i => by
    by_cases hi : i ∈ s
    · exact Or.inl (hx.1 ⟨i, hi⟩)
    · exact Or.inr (hx.2 ⟨i, hi⟩)
  have hcov : ⋃ s, A s ⊆ {x : Fin k → Plane | ∀ i, x i ∈ D} := fun x hx i => by
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx
    exact union_subset hD₁ hD₂ (hAu s x hs i)
  have hms : ∀ s, MeasurableSet (A s) := fun s => by
    have e : A s = ⋂ i, (fun x : Fin k → Plane => x i) ⁻¹' (if i ∈ s then D₁ else D₂) := by
      ext x
      simp only [hA, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro h i
        by_cases hi : i ∈ s
        · rw [ite_eq_left hi]; exact h.1 ⟨i, hi⟩
        · rw [ite_eq_right hi]; exact h.2 ⟨i, hi⟩
      · intro h
        refine ⟨fun i => ?_, fun i => ?_⟩
        · have := h i.1; rwa [ite_eq_left i.2] at this
        · have := h i.1; rwa [ite_eq_right i.2] at this
    rw [e]
    refine MeasurableSet.iInter fun i => measurable_pi_apply i ?_
    split_ifs
    · exact h₁
    · exact h₂
  have hAd : Pairwise fun s t => Disjoint (A s) (A t) := fun s t hst => by
    refine Set.disjoint_left.mpr fun x hs ht => ?_
    refine hst (Finset.ext fun i => ⟨fun hi => ?_, fun hi => ?_⟩)
    · by_contra h; exact hdis _ (hs.1 ⟨i, hi⟩) (ht.2 ⟨i, h⟩)
    · by_contra h; exact hdis _ (ht.1 ⟨i, hi⟩) (hs.2 ⟨i, h⟩)
  refine le_trans ?_ (lintegral_mono_set hcov)
  rw [lintegral_iUnion hms hAd, tsum_fintype]
  refine Finset.sum_le_sum fun s _ => ?_
  have hpt : ∀ x ∈ A s, F₁ (im fun i : s => x i) * F₂ (im fun i : {i // i ∉ s} => x i) ≤ F (im x) := by
    intro x hx
    refine le_trans (le_of_eq ?_) (hF (im x) fun z hz => by
      obtain ⟨i, rfl⟩ := mem_im.mp hz
      exact hAu s x hx i)
    congr 2
    · ext z
      rw [Finset.mem_filter, mem_im, mem_im]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨⟨i, rfl⟩, hx.1 i⟩
      · rintro ⟨⟨i, rfl⟩, hz⟩
        by_cases hi : i ∈ s
        · exact ⟨⟨i, hi⟩, rfl⟩
        · exact (hdis _ hz (hx.2 ⟨i, hi⟩)).elim
    · ext z
      rw [Finset.mem_filter, mem_im, mem_im]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨⟨i, rfl⟩, hx.2 i⟩
      · rintro ⟨⟨i, rfl⟩, hz⟩
        by_cases hi : i ∈ s
        · exact (hdis _ (hx.1 ⟨i, hi⟩) hz).elim
        · exact ⟨⟨i, hi⟩, rfl⟩
  have hc : Fintype.card {i // i ∉ s} = k - s.card := by
    rw [Fintype.card_subtype_compl]; simp
  have e1 : cT s D₁ F₁ = cT (Fin s.card) D₁ F₁ := by
    have := cT_card (κ := s) D₁ F₁
    rwa [Fintype.card_coe] at this
  have e2 : cT {i // i ∉ s} D₂ F₂ = cT (Fin (k - s.card)) D₂ F₂ := by
    have := cT_card (κ := {i // i ∉ s}) D₂ F₂
    rwa [hc] at this
  have h := lintegral_split_ge s (G := fun z => F₁ (im z)) (H := fun z => F₂ (im z)) {z : s → Plane | ∀ i, z i ∈ D₁} {z : {i // i ∉ s} → Plane | ∀ i, z i ∈ D₂}
  change cT (Fin s.card) D₁ F₁ * cT (Fin (k - s.card)) D₂ F₂ ≤ _
  rw [← e1, ← e2]
  exact h.trans (setLIntegral_mono' (hms s) hpt)

/-- Two disjoint sets; no measurability is needed. -/
theorem cI_union_ge' {D D₁ D₂ : Set Plane} (h₁ : MeasurableSet D₁) (h₂ : MeasurableSet D₂) (hD₁ : D₁ ⊆ D) (hD₂ : D₂ ⊆ D)
    (hd : Disjoint D₁ D₂) {F F₁ F₂ : Finset Plane → ℝ≥0∞}
    [DecidablePred (· ∈ D₁)] [DecidablePred (· ∈ D₂)]
    (hF : ∀ X : Finset Plane, (X : Set Plane) ⊆ D₁ ∪ D₂ → F₁ (X.filter (· ∈ D₁)) * F₂ (X.filter (· ∈ D₂)) ≤ F X) :
    cI D₁ F₁ * cI D₂ F₂ ≤ cI D F := by
  classical
  unfold cI
  set f : ℕ → ℝ≥0∞ := fun k => ((k.factorial : ℝ≥0∞))⁻¹ * cT (Fin k) D₁ F₁ with hf
  set g : ℕ → ℝ≥0∞ := fun k => ((k.factorial : ℝ≥0∞))⁻¹ * cT (Fin k) D₂ F₂ with hg
  have h1 : (∑' k, f k) * ∑' k, g k = ∑' k, ∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2 := by
    rw [← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← ENNReal.tsum_prod (f := fun i j => f i * g j),
      ← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq, ENNReal.tsum_sigma']
    refine tsum_congr fun k => ?_
    rw [tsum_fintype, ← Finset.sum_coe_sort (Finset.antidiagonal k) fun p => f p.1 * g p.2]
    rfl
  rw [h1]
  refine ENNReal.tsum_le_tsum fun k => ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (cT_union_ge h₁ h₂ hD₁ hD₂ hd hF) _)
  have h2 : ∑ s : Finset (Fin k), cT (Fin s.card) D₁ F₁ * cT (Fin (k - s.card)) D₂ F₂ =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ≥0∞) * (cT (Fin j) D₁ F₁ * cT (Fin (k - j)) D₂ F₂) := by
    have := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin k)))
      (fun j => cT (Fin j) D₁ F₁ * cT (Fin (k - j)) D₂ F₂)
    rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at this
    rw [this]
    exact Finset.sum_congr rfl fun j _ => by rw [nsmul_eq_mul]
  rw [h2, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * g j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h3 : ((k.factorial : ℝ≥0∞))⁻¹ * (k.choose j : ℝ≥0∞) =
      ((j.factorial : ℝ≥0∞))⁻¹ * (((k - j).factorial : ℝ≥0∞))⁻¹ := by
    have h4 : (k.choose j : ℝ≥0∞) * (j.factorial * (k - j).factorial) = k.factorial := by
      rw [← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have p1 : (j.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have p2 : ((k - j).factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (k - j).factorial_ne_zero
    have p3 : (k.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    rw [← ENNReal.mul_inv (Or.inl p1) (Or.inr p2)]
    refine ENNReal.eq_inv_of_mul_eq_one_left ?_
    rw [mul_assoc, h4]
    exact ENNReal.inv_mul_cancel p3 (ENNReal.natCast_ne_top _)
  have e : ((k.factorial : ℝ≥0∞))⁻¹ * ((k.choose j : ℝ≥0∞) * (cT (Fin j) D₁ F₁ * cT (Fin (k - j)) D₂ F₂)) =
      ((k.factorial : ℝ≥0∞))⁻¹ * (k.choose j : ℝ≥0∞) * (cT (Fin j) D₁ F₁ * cT (Fin (k - j)) D₂ F₂) := (mul_assoc _ _ _).symm
  rw [e, h3, hf, hg]
  dsimp only
  ring

/-- Two disjoint sets. -/
theorem cI_union_ge {D D₁ D₂ : Set Plane} (h₁ : MeasurableSet D₁) (h₂ : MeasurableSet D₂) (hD₁ : D₁ ⊆ D) (hD₂ : D₂ ⊆ D)
    (hd : Disjoint D₁ D₂) {F F₁ F₂ : Finset Plane → ℝ≥0∞} (_hF₁ : MeasF F₁) (_hF₂ : MeasF F₂)
    [DecidablePred (· ∈ D₁)] [DecidablePred (· ∈ D₂)]
    (hF : ∀ X : Finset Plane, (X : Set Plane) ⊆ D₁ ∪ D₂ → F₁ (X.filter (· ∈ D₁)) * F₂ (X.filter (· ∈ D₂)) ≤ F X) :
    cI D₁ F₁ * cI D₂ F₂ ≤ cI D F := cI_union_ge' h₁ h₂ hD₁ hD₂ hd hF

/-- Monotonicity in the region. -/
lemma cI_mono_set {D D' : Set Plane} (h : D ⊆ D') (F : Finset Plane → ℝ≥0∞) : cI D F ≤ cI D' F :=
  ENNReal.tsum_le_tsum fun k => mul_le_mul_right (lintegral_mono_set
    (fun _ hx i => h (hx i) : {x : Fin k → Plane | ∀ i, x i ∈ D} ⊆ {x | ∀ i, x i ∈ D'})) _

/-- The empty configuration. -/
lemma le_cI (D : Set Plane) (F : Finset Plane → ℝ≥0∞) : F ∅ ≤ cI D F := by
  rw [← cI_empty F]; exact cI_mono_set (empty_subset D) F

/-- Finitely many sets; `F` is at least multiplicative for unions of the sets `D i`. -/
theorem cI_prod_ge {I : Type*} [DecidableEq I] (J : Finset I) {D : I → Set Plane} (hD : ∀ i ∈ J, MeasurableSet (D i))
    (hd : (J : Set I).PairwiseDisjoint D) {F : Finset Plane → ℝ≥0∞} (hF0 : F ∅ = 1) (hFm : MeasF F)
    (hF : ∀ a ∈ J, ∀ J' ⊆ J, a ∉ J' → ∀ X X' : Finset Plane, (X : Set Plane) ⊆ D a → (X' : Set Plane) ⊆ ⋃ i ∈ J', D i →
      F X * F X' ≤ F (X ∪ X')) : ∏ i ∈ J, cI (D i) F ≤ cI (⋃ i ∈ J, D i) F := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Finset.prod_empty]
    rw [cI_empty, hF0]
  | insert a J ha ih =>
    have hJ : ∀ i ∈ J, i ∈ insert a J := fun i hi => Finset.mem_insert_of_mem hi
    have h1 := ih (fun i hi => hD i (hJ i hi)) (hd.subset (by simp)) fun b hb J' hJ' hbJ' =>
      hF b (hJ b hb) J' (hJ'.trans (Finset.subset_insert _ _)) hbJ'
    rw [Finset.prod_insert ha]
    refine (mul_le_mul_right h1 _).trans ?_
    have hdis : Disjoint (D a) (⋃ i ∈ J, D i) := by
      refine Set.disjoint_iUnion₂_right.mpr fun i hi => ?_
      exact hd (Finset.mem_coe.mpr (Finset.mem_insert_self a J)) (Finset.mem_coe.mpr (hJ i hi)) fun h => ha (h ▸ hi)
    refine cI_union_ge (hD a (Finset.mem_insert_self a J)) (Finset.measurableSet_biUnion J fun i hi => hD i (hJ i hi))
      (fun x hx => mem_iUnion₂.mpr ⟨a, Finset.mem_insert_self a J, hx⟩)
      (iUnion₂_subset fun i hi x hx => mem_iUnion₂.mpr ⟨i, hJ i hi, hx⟩) hdis hFm hFm fun X hX => ?_
    refine (hF a (Finset.mem_insert_self a J) J (Finset.subset_insert _ _) ha _ _ (fun z hz => ?_) fun z hz => ?_).trans (le_of_eq ?_)
    · exact (Finset.mem_filter.mp hz).2
    · exact (Finset.mem_filter.mp hz).2
    · congr 1
      ext z
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun h => (hX h).imp (fun h' => ⟨h, h'⟩) fun h' => ⟨h, h'⟩⟩

/-- Translations. -/
lemma cI_translate (D : Set Plane) (t : Plane) {F : Finset Plane → ℝ≥0∞}
    (hF : ∀ (κ : Type) [Fintype κ] (x : κ → Plane), F (im fun i => x i + t) = F (im x)) : cI ((· + t) ⁻¹' D) F = cI D F := by
  unfold cI
  refine tsum_congr fun k => ?_
  congr 1
  unfold cT
  have h := (measurePreserving_add_right (volume : Measure (Fin k → Plane)) fun _ => t).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addRight (fun _ : Fin k => t)).measurableEmbedding (fun x => F (im x)) {x : Fin k → Plane | ∀ i, x i ∈ D}
  rw [← h]
  refine lintegral_congr fun x => ?_
  exact (hF _ x).symm

end LJ.Low