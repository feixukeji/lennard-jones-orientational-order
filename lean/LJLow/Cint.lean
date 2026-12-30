import LJLow.Cfg

/-!
# Integrals over finite configurations

`cI D F = ∑ₖ (k!)⁻¹ ∫_{Dᵏ} F({x₁, …, xₖ}) dx` for functions `F ≥ 0` of finite sets, as a lower integral.
Only upper bounds are needed, and for these no measurability of `F` is required: for disjoint sets the
integral of a product of functions of `X ∩ Dᵢ` is at most the product of the integrals.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ

open Classical in
/-- The set of points of a labelled configuration. -/
noncomputable def im {κ : Type*} [Fintype κ] (x : κ → Plane) : Finset Plane := Finset.univ.image x

lemma mem_im {κ : Type*} [Fintype κ] {x : κ → Plane} {z : Plane} : z ∈ im x ↔ ∃ i, x i = z := by
  unfold im; simp

lemma card_im_le {κ : Type*} [Fintype κ] (x : κ → Plane) : (im x).card ≤ Fintype.card κ := by
  unfold im; exact Finset.card_image_le.trans (le_of_eq Finset.card_univ)

lemma card_im {κ : Type*} [Fintype κ] {x : κ → Plane} (hx : Function.Injective x) :
    (im x).card = Fintype.card κ := by
  unfold im; rw [Finset.card_image_of_injective _ hx, Finset.card_univ]

/-- The integral over labelled configurations in `D`. -/
noncomputable def cT (κ : Type) [Fintype κ] (D : Set Plane) (F : Finset Plane → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x in {x : κ → Plane | ∀ i, x i ∈ D}, F (im x)

/-- The integral over finite subsets of `D`. -/
noncomputable def cI (D : Set Plane) (F : Finset Plane → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k : ℕ, ((k.factorial : ℝ≥0∞))⁻¹ * cT (Fin k) D F

lemma measurableSet_pi {κ : Type} [Fintype κ] {D : Set Plane} (hD : MeasurableSet D) :
    MeasurableSet {x : κ → Plane | ∀ i, x i ∈ D} := by
  have : {x : κ → Plane | ∀ i, x i ∈ D} = univ.pi fun _ => D := by ext x; simp
  rw [this]; exact MeasurableSet.univ_pi fun _ => hD

lemma volume_pi_const {κ : Type} [Fintype κ] (D : Set Plane) :
    volume {x : κ → Plane | ∀ i, x i ∈ D} = volume D ^ Fintype.card κ := by
  have : {x : κ → Plane | ∀ i, x i ∈ D} = univ.pi fun _ => D := by ext x; simp
  rw [this, volume_pi_pi]; simp

/-- Relabelling. -/
lemma cT_congr {κ κ' : Type} [Fintype κ] [Fintype κ'] (e : κ ≃ κ') (D : Set Plane)
    (F : Finset Plane → ℝ≥0∞) : cT κ D F = cT κ' D F := by
  classical
  unfold cT
  have h := (volume_measurePreserving_piCongrLeft (fun _ : κ' => Plane) e)
  have h1 := h.setLIntegral_comp_preimage_emb
    (MeasurableEquiv.piCongrLeft (fun _ : κ' => Plane) e).measurableEmbedding
    (fun x => F (im x)) {x : κ' → Plane | ∀ i, x i ∈ D}
  rw [← h1]
  have hv : ∀ (x : κ → Plane) (i : κ), (MeasurableEquiv.piCongrLeft (fun _ : κ' => Plane) e) x (e i) = x i :=
    fun x i => Equiv.piCongrLeft_apply_apply (P := fun _ : κ' => Plane) e x i
  have hs : (MeasurableEquiv.piCongrLeft (fun _ : κ' => Plane) e) ⁻¹' {x : κ' → Plane | ∀ i, x i ∈ D} =
      {x : κ → Plane | ∀ i, x i ∈ D} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun h i => by rw [← hv x i]; exact h _, fun h i => by
      obtain ⟨j, rfl⟩ := e.surjective i; rw [hv]; exact h j⟩
  rw [hs]
  refine lintegral_congr fun x => ?_
  congr 1
  ext z
  rw [mem_im, mem_im]
  exact ⟨fun ⟨i, hi⟩ => ⟨e i, by rw [hv]; exact hi⟩, fun ⟨i, hi⟩ => by
    obtain ⟨j, rfl⟩ := e.surjective i; exact ⟨j, by rw [← hv x j]; exact hi⟩⟩

lemma cT_card {κ : Type} [Fintype κ] (D : Set Plane) (F : Finset Plane → ℝ≥0∞) :
    cT κ D F = cT (Fin (Fintype.card κ)) D F := cT_congr (Fintype.equivFin κ) D F

/-- Monotonicity; only injective configurations matter. -/
lemma cT_mono {κ : Type} [Fintype κ] {D : Set Plane} (hD : MeasurableSet D) {F G : Finset Plane → ℝ≥0∞}
    (h : ∀ X : Finset Plane, (X : Set Plane) ⊆ D → X.card ≤ Fintype.card κ → F X ≤ G X) :
    cT κ D F ≤ cT κ D G := by
  unfold cT
  refine setLIntegral_mono' (measurableSet_pi hD) fun x hx => h _ ?_ (card_im_le x)
  intro z hz
  obtain ⟨i, rfl⟩ := mem_im.mp (Finset.mem_coe.mp hz)
  exact hx i

lemma cI_mono {D : Set Plane} (hD : MeasurableSet D) {F G : Finset Plane → ℝ≥0∞}
    (h : ∀ X : Finset Plane, (X : Set Plane) ⊆ D → F X ≤ G X) : cI D F ≤ cI D G :=
  ENNReal.tsum_le_tsum fun k => mul_le_mul_right (cT_mono hD fun X hX _ => h X hX) _

/-- The basic bound. -/
lemma cT_le {κ : Type} [Fintype κ] {D : Set Plane} (hD : MeasurableSet D) {F : Finset Plane → ℝ≥0∞}
    {B : ℝ≥0∞} (h : ∀ X : Finset Plane, (X : Set Plane) ⊆ D → X.card ≤ Fintype.card κ → F X ≤ B) :
    cT κ D F ≤ B * volume D ^ Fintype.card κ := by
  classical
  refine (cT_mono hD (G := fun _ => B) h).trans (le_of_eq ?_)
  unfold cT
  rw [setLIntegral_const, volume_pi_const]

/-- Splitting of the coordinates. -/
lemma lintegral_split {κ : Type} [Fintype κ] [DecidableEq κ] (s : Finset κ) (G : (s → Plane) → ℝ≥0∞)
    (H : ({i // i ∉ s} → Plane) → ℝ≥0∞) {A : Set (s → Plane)} {B : Set ({i // i ∉ s} → Plane)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hG : ∀ z, G z ≠ ∞) (hH : ∫⁻ z in B, H z ≠ ∞) :
    ∫⁻ x in {x : κ → Plane | (fun i : s => x i) ∈ A ∧ (fun i : {i // i ∉ s} => x i) ∈ B},
      G (fun i => x i) * H (fun i => x i) ≤ (∫⁻ z in A, G z) * ∫⁻ z in B, H z := by
  have h := volume_preserving_piEquivPiSubtypeProd (fun _ : κ => Plane) (fun i => i ∈ s)
  have h1 := h.setLIntegral_comp_preimage_emb
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => Plane) (fun i => i ∈ s)).measurableEmbedding
    (fun z => G z.1 * H z.2) (A ×ˢ B)
  have h2 : ∫⁻ z in A ×ˢ B, G z.1 * H z.2 ∂(volume.prod volume) ≤ (∫⁻ z in A, G z) * ∫⁻ z in B, H z := by
    rw [← Measure.prod_restrict]
    refine (lintegral_prod_le _).trans (le_of_eq ?_)
    rw [← lintegral_mul_const' _ _ hH]
    exact lintegral_congr fun z => lintegral_const_mul' _ _ (hG z)
  refine le_trans (le_of_eq ?_) h2
  rw [Measure.volume_eq_prod] at h1
  convert h1 <;> rfl

/-- Two disjoint sets, labelled version. -/
lemma cT_union_le {k : ℕ} {D₁ D₂ : Set Plane} (h₁ : MeasurableSet D₁) (h₂ : MeasurableSet D₂)
    (hd : Disjoint D₁ D₂) {F₁ F₂ : Finset Plane → ℝ≥0∞} (hF₁ : ∀ X, F₁ X ≠ ∞)
    (hF₂ : ∀ j, cT (Fin j) D₂ F₂ ≠ ∞) [DecidablePred (· ∈ D₁)] [DecidablePred (· ∈ D₂)] :
    cT (Fin k) (D₁ ∪ D₂) (fun X => F₁ (X.filter (· ∈ D₁)) * F₂ (X.filter (· ∈ D₂))) ≤
      ∑ s : Finset (Fin k), cT (Fin s.card) D₁ F₁ * cT (Fin (k - s.card)) D₂ F₂ := by
  unfold cT
  set A : Finset (Fin k) → Set (Fin k → Plane) := fun s =>
    {x | (fun i : s => x i) ∈ {z : s → Plane | ∀ i, z i ∈ D₁} ∧
      (fun i : {i // i ∉ s} => x i) ∈ {z : {i // i ∉ s} → Plane | ∀ i, z i ∈ D₂}} with hA
  have hcov : {x : Fin k → Plane | ∀ i, x i ∈ D₁ ∪ D₂} ⊆ ⋃ s, A s := fun x hx => by
    refine Set.mem_iUnion.mpr ⟨Finset.univ.filter fun i => x i ∈ D₁, fun i => ?_, fun i => ?_⟩
    · exact (Finset.mem_filter.mp i.2).2
    · refine (hx i).resolve_left fun h => i.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  refine (lintegral_mono_set hcov).trans ((lintegral_iUnion_le _ _).trans ?_)
  rw [tsum_fintype]
  refine Finset.sum_le_sum fun s _ => ?_
  have hdis : ∀ z, z ∈ D₁ → z ∈ D₂ → False := fun z a b => Set.disjoint_left.mp hd a b
  -- the two parts of the configuration
  have hms : MeasurableSet (A s) := by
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
  have hpt : ∀ x ∈ A s, F₁ ((im x).filter (· ∈ D₁)) * F₂ ((im x).filter (· ∈ D₂)) =
      F₁ (im fun i : s => x i) * F₂ (im fun i : {i // i ∉ s} => x i) := by
    intro x hx
    congr 2
    · ext z
      rw [Finset.mem_filter, mem_im, mem_im]
      constructor
      · rintro ⟨⟨i, rfl⟩, hz⟩
        by_cases hi : i ∈ s
        · exact ⟨⟨i, hi⟩, rfl⟩
        · exact (hdis _ hz (hx.2 ⟨i, hi⟩)).elim
      · rintro ⟨i, rfl⟩; exact ⟨⟨i, rfl⟩, hx.1 i⟩
    · ext z
      rw [Finset.mem_filter, mem_im, mem_im]
      constructor
      · rintro ⟨⟨i, rfl⟩, hz⟩
        by_cases hi : i ∈ s
        · exact (hdis _ (hx.1 ⟨i, hi⟩) hz).elim
        · exact ⟨⟨i, hi⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨⟨i, rfl⟩, hx.2 i⟩
  rw [setLIntegral_congr_fun hms hpt]
  have hc : Fintype.card {i // i ∉ s} = k - s.card := by
    rw [Fintype.card_subtype_compl]; simp
  have e1 : cT s D₁ F₁ = cT (Fin s.card) D₁ F₁ := by
    have := cT_card (κ := s) D₁ F₁
    rwa [Fintype.card_coe] at this
  have e2 : cT {i // i ∉ s} D₂ F₂ = cT (Fin (k - s.card)) D₂ F₂ := by
    have := cT_card (κ := {i // i ∉ s}) D₂ F₂
    rwa [hc] at this
  have h := lintegral_split s (fun z => F₁ (im z)) (fun z => F₂ (im z))
    (measurableSet_pi h₁) (measurableSet_pi h₂) (fun z => hF₁ _) (by
      have : cT {i // i ∉ s} D₂ F₂ ≠ ∞ := by rw [e2]; exact hF₂ _
      exact this)
  refine h.trans (le_of_eq ?_)
  change cT s D₁ F₁ * cT {i // i ∉ s} D₂ F₂ = _
  rw [e1, e2]; rfl

/-- Two disjoint sets. -/
theorem cI_union_le {D₁ D₂ : Set Plane} (h₁ : MeasurableSet D₁) (h₂ : MeasurableSet D₂)
    (hd : Disjoint D₁ D₂) {F₁ F₂ : Finset Plane → ℝ≥0∞} (hF₁ : ∀ X, F₁ X ≠ ∞)
    (hF₂ : ∀ j, cT (Fin j) D₂ F₂ ≠ ∞) [DecidablePred (· ∈ D₁)] [DecidablePred (· ∈ D₂)] :
    cI (D₁ ∪ D₂) (fun X => F₁ (X.filter (· ∈ D₁)) * F₂ (X.filter (· ∈ D₂))) ≤ cI D₁ F₁ * cI D₂ F₂ := by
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
  refine (mul_le_mul_right (cT_union_le h₁ h₂ hd hF₁ hF₂) _).trans (le_of_eq ?_)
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
  rw [← mul_assoc, h3, hf, hg]
  dsimp only
  ring

/-- The empty configuration. -/
lemma cI_empty (F : Finset Plane → ℝ≥0∞) : cI ∅ F = F ∅ := by
  classical
  unfold cI
  rw [tsum_eq_single 0 fun k hk => ?_]
  · unfold cT
    have : {x : Fin 0 → Plane | ∀ i, x i ∈ (∅ : Set Plane)} = univ := by
      ext x; simp
    rw [this, Measure.restrict_univ, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
    have e : ∀ x : Fin 0 → Plane, F (im x) = F ∅ := fun x => by unfold im; simp
    simp_rw [e]
    rw [lintegral_const]
    have : volume (univ : Set (Fin 0 → Plane)) = 1 := by
      rw [volume_pi, Measure.pi_of_empty (x := isEmptyElim)]; simp
    rw [this, mul_one]
  · unfold cT
    have : {x : Fin k → Plane | ∀ i, x i ∈ (∅ : Set Plane)} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_false_eq_true]
      exact ⟨⟨0, Nat.pos_of_ne_zero hk⟩, trivial⟩
    rw [this, Measure.restrict_empty, lintegral_zero_measure, mul_zero]

/-- Finitely many disjoint sets. -/
theorem cI_prod_le {I : Type*} [DecidableEq I] (J : Finset I) {D : I → Set Plane}
    (hD : ∀ i ∈ J, MeasurableSet (D i)) (hv : ∀ i ∈ J, volume (D i) ≠ ∞)
    (hd : (J : Set I).PairwiseDisjoint D) {F : I → Finset Plane → ℝ≥0∞} {B : ℝ≥0∞} (hB1 : 1 ≤ B)
    (hB : B ≠ ∞) (hF : ∀ i ∈ J, ∀ X, F i X ≤ B ^ X.card) [∀ i, DecidablePred (· ∈ D i)] :
    cI (⋃ i ∈ J, D i) (fun X => ∏ i ∈ J, F i (X.filter (· ∈ D i))) ≤ ∏ i ∈ J, cI (D i) (F i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Finset.prod_empty]
             rw [cI_empty]
  | insert a J ha ih =>
    have hJ : ∀ i ∈ J, i ∈ insert a J := fun i hi => Finset.mem_insert_of_mem hi
    have ha' := Finset.mem_insert_self a J
    have ih' := ih (fun i hi => hD i (hJ i hi)) (fun i hi => hv i (hJ i hi))
      (hd.subset (by exact_mod_cast Finset.subset_insert a J)) (fun i hi => hF i (hJ i hi))
    set D₂ : Set Plane := ⋃ i ∈ J, D i with hD₂
    have hm₂ : MeasurableSet D₂ := Finset.measurableSet_biUnion _ fun i hi => hD i (hJ i hi)
    have hdis : Disjoint (D a) D₂ := by
      rw [hD₂, Set.disjoint_iUnion₂_right]
      exact fun i hi => hd (Finset.mem_coe.mpr ha') (Finset.mem_coe.mpr (hJ i hi)) fun e => ha (e ▸ hi)
    have hv₂ : volume D₂ ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (measure_biUnion_finset_le J D)
      exact ENNReal.sum_ne_top.mpr fun i hi => hv i (hJ i hi)
    set F₂ : Finset Plane → ℝ≥0∞ := fun X => ∏ i ∈ J, F i (X.filter (· ∈ D i)) with hF₂
    have hF₂B : ∀ X, F₂ X ≤ B ^ X.card := fun X => by
      have h1 : F₂ X ≤ ∏ i ∈ J, B ^ (X.filter (· ∈ D i)).card :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le) fun i hi => hF i (hJ i hi) _
      refine h1.trans ?_
      rw [Finset.prod_pow_eq_pow_sum]
      refine pow_le_pow_right₀ hB1 ?_
      rw [← Finset.card_biUnion fun i hi j hj hij => ?_]
      · exact Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ => Finset.filter_subset _ _)
      · refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
        exact Set.disjoint_left.mp (hd (Finset.mem_coe.mpr (hJ i hi)) (Finset.mem_coe.mpr (hJ j hj)) hij)
          (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hfin : ∀ j, cT (Fin j) D₂ F₂ ≠ ∞ := fun j => by
      refine ne_top_of_le_ne_top ?_ (cT_le (κ := Fin j) hm₂ (B := B ^ j) fun X _ hX => (hF₂B X).trans
        (pow_le_pow_right₀ hB1 (by simpa using hX)))
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hB) (ENNReal.pow_ne_top hv₂)
    rw [Finset.set_biUnion_insert, Finset.prod_insert ha]
    refine le_trans (le_of_eq ?_) ((cI_union_le (hD a ha') hm₂ hdis (F₁ := F a) (F₂ := F₂) (fun X =>
      ne_top_of_le_ne_top (ENNReal.pow_ne_top hB) (hF a ha' X)) hfin).trans (mul_le_mul_right ih' _))
    congr 1
    funext X
    rw [Finset.prod_insert ha]
    congr 1
    rw [hF₂]
    refine Finset.prod_congr rfl fun i hi => ?_
    congr 1
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun z _ => ?_
    exact ⟨fun h => ⟨Set.mem_iUnion₂.mpr ⟨i, hi, h⟩, h⟩, fun h => h.2⟩

/-- Configurations with coinciding points are negligible. -/
lemma volume_not_injective {κ : Type} [Fintype κ] : volume {x : κ → Plane | ¬ Function.Injective x} = 0 := by
  classical
  have hsub : {x : κ → Plane | ¬ Function.Injective x} ⊆
      ⋃ p : {p : κ × κ // p.1 ≠ p.2}, {x : κ → Plane | x p.1.1 = x p.1.2} := fun x hx => by
    simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hx
    obtain ⟨i, j, h, hne⟩ := hx
    exact Set.mem_iUnion.mpr ⟨⟨(i, j), hne⟩, h⟩
  refine measure_mono_null hsub (measure_iUnion_null fun p => ?_)
  set U : Submodule ℝ (κ → Plane) := LinearMap.ker
    ((LinearMap.proj p.1.1 : (κ → Plane) →ₗ[ℝ] Plane) - LinearMap.proj p.1.2) with hU
  have e : {x : κ → Plane | x p.1.1 = x p.1.2} = U := by
    ext x
    simp [hU, LinearMap.mem_ker, sub_eq_zero]
  rw [e]
  refine Measure.addHaar_submodule volume U fun htop => ?_
  have h1 : (Pi.single p.1.1 (EuclideanSpace.single 0 1) : κ → Plane) ∈ U := by rw [htop]; trivial
  rw [← SetLike.mem_coe, ← e, Set.mem_ofPred_eq, Pi.single_eq_same, Pi.single_eq_of_ne p.2.symm] at h1
  have h2 := congrFun (congrArg WithLp.ofLp h1) 0
  simp at h2

end LJ.Low
