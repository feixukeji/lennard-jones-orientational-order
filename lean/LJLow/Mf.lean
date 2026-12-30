import LJLow.VdwProof
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Borel functions of configurations

`MF F` says that `F` is a Borel function of the labelled configurations.  For such functions the integrals `cI` over a disjoint union
are iterated integrals (Tonelli), Hölder's inequality holds, and there are the following two consequences:
* Finner's inequality for functions which depend on the particles in parts of a set of squares,
* a lower bound of Jensen's type.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ LJ.LowStatement

/-- `F` is a Borel function of the labelled configurations. -/
def MF {β : Type*} [MeasurableSpace β] (F : Finset Plane → β) : Prop := ∀ k : ℕ, Measurable fun x : Fin k → Plane => F (im x)

lemma im_equiv_comp {κ κ' : Type*} [Fintype κ] [Fintype κ'] (e : κ ≃ κ') (x : κ' → Plane) : im (fun i => x (e i)) = im x := by
  ext z; rw [mem_im, mem_im]
  exact ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by rw [e.apply_symm_apply]; exact hi⟩⟩

section
variable {β : Type*} [MeasurableSpace β] {F : Finset Plane → β}

lemma MF.fin (hF : MF F) (κ : Type*) [Fintype κ] : Measurable fun x : κ → Plane => F (im x) := by
  have e := Fintype.equivFin κ
  have h : (fun x : κ → Plane => F (im x)) = fun x => F (im fun i => x (e.symm i)) := by
    funext x; rw [im_equiv_comp]
  rw [h]
  exact (hF _).comp (Measurable.of_eval fun i => measurable_pi_apply _)

lemma MF.pair (hF : MF F) (κ κ' : Type*) [Fintype κ] [Fintype κ'] :
    Measurable fun p : (κ → Plane) × (κ' → Plane) => F (im p.1 ∪ im p.2) := by
  have h : (fun p : (κ → Plane) × (κ' → Plane) => F (im p.1 ∪ im p.2)) = fun p => F (im (Sum.elim p.1 p.2)) := by
    funext p; congr 1; ext z
    rw [Finset.mem_union, mem_im, mem_im, mem_im]
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨Sum.inl i, hi⟩
      · exact ⟨Sum.inr i, hi⟩
    · rintro ⟨i | i, hi⟩
      · exact Or.inl ⟨i, hi⟩
      · exact Or.inr ⟨i, hi⟩
  rw [h]
  refine (hF.fin (κ ⊕ κ')).comp (Measurable.of_eval fun i => ?_)
  rcases i with i | i
  · exact (measurable_pi_apply i).comp measurable_fst
  · exact (measurable_pi_apply i).comp measurable_snd

lemma exists_im (X : Finset Plane) : ∃ x : Fin X.card → Plane, im x = X :=
  ⟨fun i => (X.equivFin.symm i).1, by
    ext z; rw [mem_im]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (X.equivFin.symm i).2, fun hz => ⟨X.equivFin ⟨z, hz⟩, by simp⟩⟩⟩

lemma MF.sec (hF : MF F) (X : Finset Plane) : MF fun Y => F (X ∪ Y) := fun k => by
  obtain ⟨x, hx⟩ := exists_im X
  have := (hF.pair (Fin X.card) (Fin k)).comp (measurable_prodMk_left (x := x))
  simp only [Function.comp_def, hx] at this
  exact this

lemma MF.comp {γ : Type*} [MeasurableSpace γ] {g : β → γ} (hg : Measurable g) (hF : MF F) : MF fun X => g (F X) := fun k => hg.comp (hF k)

lemma MF.const (c : β) : MF fun _ => c := fun _ => measurable_const

/-- Restriction to a Borel set. -/
lemma MF.filter (hF : MF F) {D : Set Plane} (hD : MeasurableSet D) [DecidablePred (· ∈ D)] : MF fun X => F (X.filter (· ∈ D)) := by
  classical
  intro k t ht
  have h : (fun x : Fin k → Plane => F ((im x).filter (· ∈ D))) ⁻¹' t =
      ⋃ s : Finset (Fin k), ({x | ∀ i, x i ∈ D ↔ i ∈ s} ∩ {x | F (im fun i : s => x i) ∈ t}) := by
    have key : ∀ (x : Fin k → Plane) (s : Finset (Fin k)), (∀ i, x i ∈ D ↔ i ∈ s) → (im x).filter (· ∈ D) = im fun i : s => x i := by
      intro x s hs
      ext z
      rw [Finset.mem_filter, mem_im, mem_im]
      constructor
      · rintro ⟨⟨i, rfl⟩, hz⟩; exact ⟨⟨i, (hs i).mp hz⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨⟨i, rfl⟩, (hs i).mpr i.2⟩
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hx
      have hs : ∀ i, x i ∈ D ↔ i ∈ Finset.univ.filter fun i => x i ∈ D := fun i => by simp
      exact ⟨_, hs, by rw [← key x _ hs]; exact hx⟩
    · rintro ⟨s, hs, hx⟩
      rw [key x s hs]; exact hx
  rw [h]
  refine MeasurableSet.iUnion fun s => MeasurableSet.inter ?_ ?_
  · rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    have h1 : MeasurableSet {x : Fin k → Plane | x i ∈ D} := measurable_pi_apply i hD
    by_cases hi : i ∈ s
    · simpa [hi] using h1
    · have h2 : {x : Fin k → Plane | x i ∈ D ↔ i ∈ s} = {x | x i ∈ D}ᶜ := by ext x; simp [hi]
      rw [h2]; exact h1.compl
  · exact ((hF.fin s).comp (Measurable.of_eval fun i : s => measurable_pi_apply i.1)) ht

/-- Functions of the occupied cells are Borel. -/
lemma MF.occ (M : ℕ) (g : Finset (ℤ × ℤ) → β) : MF fun X => g (X.image (cellIx M)) := fun k => by
  have h1 : Measurable (cellIx M) := by
    unfold cellIx
    refine Measurable.prodMk (Int.measurable_floor.comp ?_) (Int.measurable_floor.comp ?_)
    · exact measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
    · exact measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  have h2 : (fun x : Fin k → Plane => g ((im x).image (cellIx M))) =
      (fun c : Fin k → ℤ × ℤ => g (Finset.univ.image c)) ∘ fun x i => cellIx M (x i) := by
    funext x
    simp only [Function.comp_def]
    congr 1; ext c
    simp only [Finset.mem_image, mem_im, Finset.mem_univ, true_and]
    exact ⟨fun ⟨z, ⟨i, hi⟩, hz⟩ => ⟨i, by rw [hi]; exact hz⟩, fun ⟨i, hi⟩ => ⟨_, ⟨i, rfl⟩, hi⟩⟩
  rw [h2]
  exact (measurable_of_countable _).comp (Measurable.of_eval fun i => h1.comp (measurable_pi_apply (X := fun _ : Fin k => Plane) i))

end

/-- Sums over the points of a configuration. -/
lemma measurable_sum_im {P β : Type*} [MeasurableSpace P] [MeasurableSpace β] [AddCommMonoid β] [MeasurableAdd₂ β] {g : P × Plane → β}
    (hg : Measurable g) (k : ℕ) : Measurable fun p : P × (Fin k → Plane) => ∑ z ∈ im p.2, g (p.1, z) := by
  classical
  have h : ∀ (q : P) (x : Fin k → Plane), ∑ z ∈ im x, g (q, z) = ∑ i, if ∀ j, j < i → x j ≠ x i then g (q, x i) else 0 := fun q x => by
    rw [← Finset.sum_filter]
    have h1 : im x = (Finset.univ.filter fun i => ∀ j, j < i → x j ≠ x i).image x := by
      ext z
      rw [mem_im, Finset.mem_image]
      constructor
      · rintro ⟨i, rfl⟩
        have hne : (Finset.univ.filter fun j => x j = x i).Nonempty := ⟨i, by simp⟩
        refine ⟨_, ?_, (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj h => ?_⟩
        have h2 := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        exact absurd (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans h2⟩)) (not_le.mpr hj)
      · rintro ⟨i, -, hi⟩; exact ⟨i, hi⟩
    rw [h1, Finset.sum_image]
    intro i hi j hj hij
    rcases lt_trichotomy i j with h2 | h2 | h2
    · exact absurd hij ((Finset.mem_filter.mp hj).2 i h2)
    · exact h2
    · exact absurd hij.symm ((Finset.mem_filter.mp hi).2 j h2)
  simp_rw [h]
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ (hg.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))) measurable_const
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => ?_
  by_cases hj : j < i
  · simp only [hj, forall_const]
    exact (measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_snd) ((measurable_pi_apply i).comp measurable_snd)).compl
  · simp [hj]

lemma MF.sum {β : Type*} [MeasurableSpace β] [AddCommMonoid β] [MeasurableAdd₂ β] {g : Plane → β} (hg : Measurable g) :
    MF fun X => ∑ z ∈ X, g z := fun k => by
  have h := (measurable_sum_im (P := Unit) (g := fun p => g p.2) (hg.comp measurable_snd) k).comp (measurable_prodMk_left (x := ()))
  exact h

lemma measurable_sum_im' {k : ℕ} {g : (Fin k → Plane) × Plane → ℝ} (hg : Measurable g) :
    Measurable fun x : Fin k → Plane => ∑ z ∈ im x, g (x, z) := by
  have h := measurable_sum_im hg k
  have h4 : Measurable fun x : Fin k → Plane => (x, x) := measurable_id.prodMk measurable_id
  exact h.comp h4

lemma MF.sum₂ {g : Plane × Plane → ℝ} (hg : Measurable g) : MF fun X => ∑ z ∈ X, ∑ w ∈ X, g (z, w) := by
  intro k
  have h1 := (measurable_sum_im hg k).comp (measurable_swap (α := Fin k → Plane) (β := Plane))
  exact measurable_sum_im' h1
lemma MF.EF (m n : ℝ) : MF (Low.EF m n) := by
  have h : Measurable fun p : Plane × Plane => Gen.V m n ‖p.1 - p.2‖ := (measurable_V m n).comp (measurable_fst.sub measurable_snd).norm
  intro k
  unfold Low.EF
  exact measurable_const.mul (MF.sum₂ h k)

lemma MF.card : MF fun X : Finset Plane => (X.card : ℝ) := by
  have h := MF.sum (g := fun _ : Plane => (1 : ℝ)) measurable_const
  simpa using h

lemma MF.gW (m n β μ : ℝ) : MF (Low.gW m n β μ) := fun k => by
  unfold Low.gW
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul ((measurable_const.mul (MF.card k)).sub (MF.EF m n k))))

/-! ### Tonelli -/

lemma MF.cT_sec {F : Finset Plane → ℝ≥0∞} (hF : MF F) (κ : Type) [Fintype κ] (D : Set Plane) : MF fun X => cT κ D fun Y => F (X ∪ Y) := fun k => by
  unfold cT
  exact (hF.pair (Fin k) κ).lintegral_prod_right'

lemma MF.cI_sec {F : Finset Plane → ℝ≥0∞} (hF : MF F) (D : Set Plane) : MF fun X => cI D fun Y => F (X ∪ Y) := fun k => by
  unfold cI
  exact Measurable.tsum fun j => measurable_const.mul (hF.cT_sec (Fin j) D k)

lemma sum_count (J : ℕ → ℕ → ℝ≥0∞) : ∑' k : ℕ, ((k.factorial : ℝ≥0∞))⁻¹ * ∑ s : Finset (Fin k), J s.card (k - s.card) =
    ∑' i : ℕ, ∑' j : ℕ, ((i.factorial : ℝ≥0∞))⁻¹ * (((j.factorial : ℝ≥0∞))⁻¹ * J i j) := by
  classical
  have h1 : ∑' i : ℕ, ∑' j : ℕ, ((i.factorial : ℝ≥0∞))⁻¹ * (((j.factorial : ℝ≥0∞))⁻¹ * J i j) =
      ∑' k, ∑ p ∈ Finset.antidiagonal k, ((p.1.factorial : ℝ≥0∞))⁻¹ * (((p.2.factorial : ℝ≥0∞))⁻¹ * J p.1 p.2) := by
    rw [← ENNReal.tsum_prod (f := fun i j => ((i.factorial : ℝ≥0∞))⁻¹ * (((j.factorial : ℝ≥0∞))⁻¹ * J i j)),
      ← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq, ENNReal.tsum_sigma']
    refine tsum_congr fun k => ?_
    rw [tsum_fintype, ← Finset.sum_coe_sort (Finset.antidiagonal k) fun p => ((p.1.factorial : ℝ≥0∞))⁻¹ * (((p.2.factorial : ℝ≥0∞))⁻¹ * J p.1 p.2)]
    rfl
  rw [h1]
  refine tsum_congr fun k => ?_
  have h2 : ∑ s : Finset (Fin k), J s.card (k - s.card) = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ≥0∞) * J j (k - j) := by
    have := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin k))) (fun j => J j (k - j))
    rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at this
    rw [this]
    exact Finset.sum_congr rfl fun j _ => by rw [nsmul_eq_mul]
  rw [h2, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => ((i.factorial : ℝ≥0∞))⁻¹ * (((j.factorial : ℝ≥0∞))⁻¹ * J i j)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h3 : ((k.factorial : ℝ≥0∞))⁻¹ * (k.choose j : ℝ≥0∞) = ((j.factorial : ℝ≥0∞))⁻¹ * (((k - j).factorial : ℝ≥0∞))⁻¹ := by
    have h4 : (k.choose j : ℝ≥0∞) * (j.factorial * (k - j).factorial) = k.factorial := by
      rw [← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have p1 : (j.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have p2 : ((k - j).factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (k - j).factorial_ne_zero
    have p3 : (k.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    rw [← ENNReal.mul_inv (Or.inl p1) (Or.inr p2)]
    refine ENNReal.eq_inv_of_mul_eq_one_left ?_
    rw [mul_assoc, h4]
    exact ENNReal.inv_mul_cancel p3 (ENNReal.natCast_ne_top _)
  rw [← mul_assoc, h3, mul_assoc]

lemma cT_union_eq {k : ℕ} {D₁ D₂ : Set Plane} (h₁ : MeasurableSet D₁) (h₂ : MeasurableSet D₂) (hd : Disjoint D₁ D₂) {F : Finset Plane → ℝ≥0∞}
    (hF : MF F) : cT (Fin k) (D₁ ∪ D₂) F = ∑ s : Finset (Fin k), cT (Fin s.card) D₁ fun X => cT (Fin (k - s.card)) D₂ fun Y => F (X ∪ Y) := by
  classical
  set A : Finset (Fin k) → Set (Fin k → Plane) := fun s => ⋂ i, (fun x : Fin k → Plane => x i) ⁻¹' (if i ∈ s then D₁ else D₂) with hA
  have hdis : ∀ z, z ∈ D₁ → z ∈ D₂ → False := fun z a b => Set.disjoint_left.mp hd a b
  have hmA : ∀ s x, x ∈ A s ↔ ∀ i, x i ∈ (if i ∈ s then D₁ else D₂) := fun s x => by simp [hA]
  have hms : ∀ s, MeasurableSet (A s) := fun s => MeasurableSet.iInter fun i => measurable_pi_apply i (by split_ifs; exacts [h₁, h₂])
  have hcov : {x : Fin k → Plane | ∀ i, x i ∈ D₁ ∪ D₂} = ⋃ s, A s := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, hmA]
    constructor
    · intro hx
      refine ⟨Finset.univ.filter fun i => x i ∈ D₁, fun i => ?_⟩
      by_cases h : x i ∈ D₁
      · rw [ite_eq_left (by simp [h])]; exact h
      · rw [ite_eq_right (by simp [h])]; exact (hx i).resolve_left h
    · rintro ⟨s, hs⟩ i
      have := hs i
      split_ifs at this
      exacts [Or.inl this, Or.inr this]
  have hAd : Pairwise fun s t => Disjoint (A s) (A t) := fun s t hst => by
    refine Set.disjoint_left.mpr fun x hs ht => hst (Finset.ext fun i => ?_)
    have a := (hmA s x).mp hs i
    have b := (hmA t x).mp ht i
    by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ t <;> simp only [h1, h2, ite_true, ite_false] at a b ⊢
    · exact (hdis _ a b).elim
    · exact (hdis _ b a).elim
  unfold cT
  rw [hcov, lintegral_iUnion hms hAd, tsum_fintype]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hc : Fintype.card {i // i ∉ s} = k - s.card := by
    rw [Fintype.card_subtype_compl]; simp
  have e1 : cT (Fin s.card) D₁ (fun X => cT (Fin (k - s.card)) D₂ fun Y => F (X ∪ Y)) = cT s D₁ fun X => cT {i // i ∉ s} D₂ fun Y => F (X ∪ Y) := by
    have g1 := cT_card (κ := s) D₁ fun X => cT {i // i ∉ s} D₂ fun Y => F (X ∪ Y)
    rw [Fintype.card_coe] at g1
    rw [g1]
    congr 1; funext X
    have g2 := cT_card (κ := {i // i ∉ s}) D₂ fun Y => F (X ∪ Y)
    rw [hc] at g2
    exact g2.symm
  change _ = cT (Fin s.card) D₁ (fun X => cT (Fin (k - s.card)) D₂ fun Y => F (X ∪ Y))
  rw [e1]
  unfold cT
  have h := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin k => Plane) (fun i => i ∈ s)
  have h1 := h.setLIntegral_comp_preimage_emb
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k => Plane) (fun i => i ∈ s)).measurableEmbedding
    (fun z => F (im z.1 ∪ im z.2)) ({z : s → Plane | ∀ i, z i ∈ D₁} ×ˢ {z : {i // i ∉ s} → Plane | ∀ i, z i ∈ D₂})
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (hF.pair _ _).aemeasurable] at h1
  refine Eq.trans ?_ (h1.trans (by congr!))
  have e2 : (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k => Plane) (fun i => i ∈ s)) ⁻¹'
      ({z : s → Plane | ∀ i, z i ∈ D₁} ×ˢ {z : {i // i ∉ s} → Plane | ∀ i, z i ∈ D₂}) = A s := by
    ext x
    rw [hmA]
    constructor
    · intro hx i
      by_cases hi : i ∈ s
      · rw [ite_eq_left hi]; exact hx.1 ⟨i, hi⟩
      · rw [ite_eq_right hi]; exact hx.2 ⟨i, hi⟩
    · intro hx
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have := hx i.1; rwa [ite_eq_left i.2] at this
      · have := hx i.1; rwa [ite_eq_right i.2] at this
  rw [e2]
  refine lintegral_congr fun x => ?_
  congr 1
  ext z
  rw [Finset.mem_union, mem_im, mem_im, mem_im]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i ∈ s
    · exact Or.inl ⟨⟨i, hi⟩, rfl⟩
    · exact Or.inr ⟨⟨i, hi⟩, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨i.1, rfl⟩
    · exact ⟨i.1, rfl⟩

lemma cT_tsum {κ : Type} [Fintype κ] {D : Set Plane} {F : ℕ → Finset Plane → ℝ≥0∞} (hF : ∀ j, MF (F j)) :
    cT κ D (fun X => ∑' j, F j X) = ∑' j, cT κ D (F j) := by
  unfold cT; exact lintegral_tsum fun j => ((hF j).fin κ).aemeasurable

/-- The integral over a disjoint union is an iterated integral. -/
theorem cI_union_eq {D₁ D₂ : Set Plane} (h₁ : MeasurableSet D₁) (h₂ : MeasurableSet D₂) (hd : Disjoint D₁ D₂) {F : Finset Plane → ℝ≥0∞}
    (hF : MF F) : cI (D₁ ∪ D₂) F = cI D₁ fun X => cI D₂ fun Y => F (X ∪ Y) := by
  have h : ∀ k, cT (Fin k) (D₁ ∪ D₂) F = _ := fun k => cT_union_eq h₁ h₂ hd hF
  unfold cI
  simp_rw [h]
  rw [sum_count fun i j => cT (Fin i) D₁ fun X => cT (Fin j) D₂ fun Y => F (X ∪ Y)]
  refine tsum_congr fun i => ?_
  have h1 := cT_tsum (κ := Fin i) (D := D₁) (F := fun j X => ((j.factorial : ℝ≥0∞))⁻¹ * cT (Fin j) D₂ fun Y => F (X ∪ Y))
    (fun j k => measurable_const.mul (hF.cT_sec (Fin j) D₂ k))
  rw [h1, ENNReal.tsum_mul_left]
  congr 1
  refine tsum_congr fun j => ?_
  rw [cT_const_mul (ENNReal.inv_ne_top.mpr (by exact_mod_cast j.factorial_ne_zero))]

/-! ### The integral as an integral over one measure space -/

/-- The space of the labelled configurations. -/
abbrev Om : Type := Σ k : ℕ, (Fin k → Plane)

/-- The measure `Π_D` on the labelled configurations. -/
noncomputable def cfgM (D : Set Plane) : Measure Om :=
  Measure.sum fun k : ℕ => ((k.factorial : ℝ≥0∞))⁻¹ • ((volume.restrict {x : Fin k → Plane | ∀ i, x i ∈ D}).map (Sigma.mk k))

lemma measurable_om {β : Type*} [MeasurableSpace β] {g : Om → β} (h : ∀ k, Measurable fun x : Fin k → Plane => g ⟨k, x⟩) : Measurable g :=
  fun s hs => by
    refine MeasurableSpace.measurableSet_iInf.mpr fun k => ?_
    exact h k hs

lemma measurable_mk (k : ℕ) : Measurable (fun x : Fin k → Plane => (⟨k, x⟩ : Om)) := fun s hs => MeasurableSpace.measurableSet_iInf.mp hs k

lemma MF.om {β : Type*} [MeasurableSpace β] {F : Finset Plane → β} (hF : MF F) : Measurable fun ω : Om => F (im ω.2) := measurable_om fun k => hF k

lemma cI_eq {F : Finset Plane → ℝ≥0∞} (hF : MF F) (D : Set Plane) : cI D F = ∫⁻ ω, F (im ω.2) ∂cfgM D := by
  unfold cfgM cI cT
  rw [lintegral_sum_measure]
  refine tsum_congr fun k => ?_
  rw [lintegral_smul_measure, lintegral_map hF.om (measurable_mk k), smul_eq_mul]

section
variable {D : Set Plane} {F G : Finset Plane → ℝ≥0∞}

lemma MF.mul (hF : MF F) (hG : MF G) : MF fun X => F X * G X := fun k => (hF k).mul (hG k)
lemma MF.add (hF : MF F) (hG : MF G) : MF fun X => F X + G X := fun k => (hF k).add (hG k)

lemma MF.finsum {ι : Type*} {s : Finset ι} {F : ι → Finset Plane → ℝ≥0∞} (hF : ∀ i ∈ s, MF (F i)) : MF fun X => ∑ i ∈ s, F i X := fun k =>
  Finset.measurable_sum _ fun i hi => hF i hi k

lemma MF.finprod {ι : Type*} {s : Finset ι} {F : ι → Finset Plane → ℝ≥0∞} (hF : ∀ i ∈ s, MF (F i)) : MF fun X => ∏ i ∈ s, F i X := fun k =>
  Finset.measurable_prod _ fun i hi => hF i hi k

lemma cI_add (hF : MF F) (hG : MF G) : cI D (fun X => F X + G X) = cI D F + cI D G := by
  rw [cI_eq (hF.add hG), cI_eq hF, cI_eq hG, lintegral_add_left hF.om]

lemma cI_finsum {ι : Type*} {s : Finset ι} {F : ι → Finset Plane → ℝ≥0∞} (hF : ∀ i ∈ s, MF (F i)) :
    cI D (fun X => ∑ i ∈ s, F i X) = ∑ i ∈ s, cI D (F i) := by
  rw [cI_eq (MF.finsum hF), lintegral_finsetSum' s fun i hi => (hF i hi).om.aemeasurable]
  exact Finset.sum_congr rfl fun i hi => (cI_eq (hF i hi) D).symm

lemma cI_mul_left (hF : MF F) (c : ℝ≥0∞) : cI D (fun X => c * F X) = c * cI D F := by
  rw [cI_eq (fun k => measurable_const.mul (hF k)), cI_eq hF, lintegral_const_mul _ hF.om]

/-- Hölder's inequality with equal exponents. -/
lemma cI_holder {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {F : ι → Finset Plane → ℝ≥0∞} (hF : ∀ i ∈ s, MF (F i)) :
    cI D (fun X => ∏ i ∈ s, F i X ^ (1 / s.card : ℝ)) ≤ ∏ i ∈ s, cI D (F i) ^ (1 / s.card : ℝ) := by
  have h0 : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  rw [cI_eq (MF.finprod fun i hi k => (hF i hi k).pow_const _)]
  refine (ENNReal.lintegral_prod_norm_pow_le s (fun i hi => (hF i hi).om.aemeasurable) ?_ fun _ _ => by positivity).trans (le_of_eq ?_)
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel h0]
  · exact Finset.prod_congr rfl fun i hi => by rw [cI_eq (hF i hi)]

/-- A bound of Jensen's type: if `∫ L w ≤ a ∫ w`, then `∫ e^{-L} w ≥ e^{-a} ∫ w`. -/
theorem cI_jensen {w : Finset Plane → ℝ≥0∞} {L : Finset Plane → ℝ} (hw : MF w) (hL : MF L) {a : ℝ} (ha : 0 ≤ a)
    (hfin : cI D w ≠ ∞) (hL0 : ∀ X, 0 ≤ L X) (h : cI D (fun X => w X * ENNReal.ofReal (L X)) ≤ ENNReal.ofReal a * cI D w) :
    ENNReal.ofReal (Real.exp (-a)) * cI D w ≤ cI D fun X => w X * ENNReal.ofReal (Real.exp (-L X)) := by
  have hm1 : MF fun X => w X * ENNReal.ofReal (Real.exp (-L X)) := fun k =>
    (hw k).mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hL k).neg))
  have hm2 : MF fun X => w X * ENNReal.ofReal (L X) := fun k => (hw k).mul (ENNReal.measurable_ofReal.comp (hL k))
  have h1 : ENNReal.ofReal (Real.exp (-a) * (1 + a)) * cI D w ≤
      cI D (fun X => w X * ENNReal.ofReal (Real.exp (-L X))) + ENNReal.ofReal (Real.exp (-a)) * cI D fun X => w X * ENNReal.ofReal (L X) := by
    rw [← cI_mul_left hw, ← cI_mul_left hm2, ← cI_add hm1 fun k => measurable_const.mul (hm2 k)]
    refine ENNReal.tsum_le_tsum fun k => mul_le_mul_right (lintegral_mono fun x => ?_) _
    dsimp only
    rw [mul_comm (ENNReal.ofReal (Real.exp (-a))), mul_assoc, ← ENNReal.ofReal_mul (hL0 _), ← mul_add, ← ENNReal.ofReal_add (Real.exp_nonneg _)
      (mul_nonneg (hL0 _) (Real.exp_nonneg _)), mul_comm]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    have h2 := Real.add_one_le_exp (a - L (im x))
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg (-a))
    rw [← Real.exp_add, show -a + (a - L (im x)) = -L (im x) by ring] at h3
    linarith
  have h2 : ENNReal.ofReal (Real.exp (-a)) * cI D (fun X => w X * ENNReal.ofReal (L X)) ≤ ENNReal.ofReal (Real.exp (-a) * a) * cI D w := by
    refine (mul_le_mul_right h _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have h3 : ENNReal.ofReal (Real.exp (-a) * (1 + a)) * cI D w = ENNReal.ofReal (Real.exp (-a)) * cI D w + ENNReal.ofReal (Real.exp (-a) * a) * cI D w := by
    rw [← add_mul, ← ENNReal.ofReal_add (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) ha)]
    congr 2; ring
  rw [h3] at h1
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)).mp (h1.trans (add_le_add_right h2 _))

end

/-! ### Finner's inequality -/

/-- The particles in the squares of `I`. -/
noncomputable def res (I : Finset (ℤ × ℤ)) (X : Finset Plane) : Finset Plane := X.filter fun z => sqIx z ∈ I

lemma mem_res {I : Finset (ℤ × ℤ)} {X : Finset Plane} {z : Plane} : z ∈ res I X ↔ z ∈ X ∧ sqIx z ∈ I := Finset.mem_filter

lemma MF.res {β : Type*} [MeasurableSpace β] {F : Finset Plane → β} (hF : MF F) (I : Finset (ℤ × ℤ)) : MF fun X => F (Low.res I X) := by
  classical
  have h := hF.filter (measurableSet_region (I : Set (ℤ × ℤ)))
  have e : ∀ X : Finset Plane, X.filter (· ∈ region (I : Set (ℤ × ℤ))) = Low.res I X := fun X =>
    Finset.filter_congr fun z _ => by rw [mem_region]; exact Finset.mem_coe
  simp_rw [e] at h
  exact h

lemma res_union (I : Finset (ℤ × ℤ)) (X Y : Finset Plane) : res I (X ∪ Y) = res I X ∪ res I Y := by
  ext z; simp only [mem_res, Finset.mem_union]; tauto

lemma res_empty (I : Finset (ℤ × ℤ)) : res I ∅ = ∅ := by unfold res; simp

lemma region_insert (q : ℤ × ℤ) (S : Finset (ℤ × ℤ)) : region ((insert q S : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) = unitSq q ∪ region (S : Set (ℤ × ℤ)) := by
  ext z; simp only [mem_region, Finset.coe_insert, Set.mem_insert_iff, Set.mem_union, mem_unitSq, Finset.mem_coe]

theorem finner_cI {ι : Type*} [DecidableEq ι] (J : Finset ι) {k : ℕ} (hk : 0 < k) (I : ι → Finset (ℤ × ℤ)) (S : Finset (ℤ × ℤ))
    (hS : ∀ q ∈ S, (J.filter fun x => q ∈ I x).card = k) (f : ι → Finset Plane → ℝ≥0∞) (hf : ∀ x, MF (f x)) :
    cI (region (S : Set (ℤ × ℤ))) (fun X => ∏ x ∈ J, f x (res (I x) X) ^ (1 / k : ℝ)) ≤
      ∏ x ∈ J, cI (region ((S ∩ I x : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) (f x) ^ (1 / k : ℝ) := by
  classical
  have hreg0 : region ((∅ : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) = ∅ := by ext z; simp [mem_region]
  induction S using Finset.induction_on generalizing f with
  | empty =>
    rw [hreg0, cI_empty]
    refine le_of_eq (Finset.prod_congr rfl fun x _ => ?_)
    rw [Finset.empty_inter, hreg0, cI_empty, res_empty]
  | insert q S hq ih =>
    have hS' : ∀ q' ∈ S, (J.filter fun x => q' ∈ I x).card = k := fun q' h => hS q' (Finset.mem_insert_of_mem h)
    have hmq : MeasurableSet (unitSq q) := by
      have := measurableSet_region ({q} : Set (ℤ × ℤ))
      rwa [show region ({q} : Set (ℤ × ℤ)) = unitSq q by ext z; simp [mem_region, mem_unitSq]] at this
    have hdq : ∀ T : Finset (ℤ × ℤ), q ∉ T → Disjoint (unitSq q) (region (T : Set (ℤ × ℤ))) := fun T hT => by
      refine Set.disjoint_left.mpr fun z h1 h2 => hT ?_
      rw [mem_unitSq] at h1; rw [mem_region] at h2
      exact h1 ▸ Finset.mem_coe.mp h2
    have hF : MF fun X => ∏ x ∈ J, f x (res (I x) X) ^ (1 / k : ℝ) := MF.finprod fun x _ k => ((hf x).res (I x) k).pow_const _
    rw [region_insert, cI_union_eq hmq (measurableSet_region _) (hdq S hq) hF]
    -- the functions of the particles in the square `q`
    set g : ι → Finset Plane → ℝ≥0∞ := fun x Y => cI (region ((S ∩ I x : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) fun X => f x (Y ∪ X) with hg
    have hgm : ∀ x, MF (g x) := fun x => (hf x).cI_sec _
    have h1 : ∀ Y : Finset Plane, (Y : Set Plane) ⊆ unitSq q → cI (region (S : Set (ℤ × ℤ))) (fun X => ∏ x ∈ J, f x (res (I x) (Y ∪ X)) ^ (1 / k : ℝ)) ≤
        (∏ x ∈ J.filter fun x => q ∈ I x, g x Y ^ (1 / k : ℝ)) * ∏ x ∈ J.filter fun x => ¬ q ∈ I x, g x ∅ ^ (1 / k : ℝ) := fun Y hY => by
      have h2 : ∀ x, res (I x) Y = if q ∈ I x then Y else ∅ := fun x => by
        ext z
        rw [mem_res]
        by_cases hz : z ∈ Y
        · rw [mem_unitSq.mp (hY hz)]
          by_cases hx : q ∈ I x <;> simp [hx, hz]
        · by_cases hx : q ∈ I x <;> simp [hx, hz]
      have h3 := ih hS' (fun x X => f x (res (I x) Y ∪ X)) fun x => (hf x).sec _
      simp_rw [res_union]
      refine h3.trans (le_of_eq ?_)
      rw [← Finset.prod_filter_mul_prod_filter_not J fun x => q ∈ I x]
      congr 1
      · refine Finset.prod_congr rfl fun x hx => ?_
        rw [h2, ite_eq_left (Finset.mem_filter.mp hx).2]
      · refine Finset.prod_congr rfl fun x hx => ?_
        rw [h2, ite_eq_right (Finset.mem_filter.mp hx).2]
    refine (cI_mono hmq fun Y hY => h1 Y hY).trans ?_
    have hJ := hS q (Finset.mem_insert_self q S)
    have hne : (J.filter fun x => q ∈ I x).Nonempty := Finset.card_pos.mp (by rw [hJ]; exact hk)
    have h4 := cI_holder (D := unitSq q) (J.filter fun x => q ∈ I x) hne (F := g) fun x _ => hgm x
    rw [hJ] at h4
    simp_rw [mul_comm (∏ x ∈ J.filter fun x => q ∈ I x, _ ^ (1 / k : ℝ))]
    rw [cI_mul_left (MF.finprod fun x _ k => (hgm x k).pow_const _), mul_comm]
    refine (mul_le_mul_left h4 _).trans (le_of_eq ?_)
    rw [← Finset.prod_filter_mul_prod_filter_not J fun x => q ∈ I x]
    congr 1
    · refine Finset.prod_congr rfl fun x hx => ?_
      have hx' := (Finset.mem_filter.mp hx).2
      congr 1
      rw [Finset.insert_inter_of_mem hx', region_insert, cI_union_eq hmq (measurableSet_region _)
        (hdq _ fun h => hq (Finset.mem_of_mem_inter_left h)) (hf x)]
    · refine Finset.prod_congr rfl fun x hx => ?_
      have hx' := (Finset.mem_filter.mp hx).2
      congr 1
      rw [Finset.insert_inter_of_notMem hx', hg]
      dsimp only
      simp_rw [Finset.empty_union]

end LJ.Low
