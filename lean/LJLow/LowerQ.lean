import LJLow.Quad
import LJLow.Harm

/-!
# Lower bounds for Gaussian integrals over small displacements

`Iq M D t z` is the integral of `exp (-t q / 2)` over the displacements in `D`, where `q` is the quadratic
form with the kernel `M` for the sites `z`.  It is supermultiplicative (Jensen's inequality for a change of
sign), so that a large finite set of sites can be decomposed into translates of a fixed box and single sites.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal

namespace LJ.Low

open LJ

section
variable {κ : Type} [Fintype κ]

/-- The integral of the quadratic form over small displacements. -/
noncomputable def Iq (M : Site → Matrix (Fin 2) (Fin 2) ℝ) (D : Set Plane) (t : ℝ) (z : κ → Site) : ℝ≥0∞ :=
  ∫⁻ y in {y : κ → Plane | ∀ i, y i ∈ D}, ENNReal.ofReal (Real.exp (-(t / 2) * (co y ⬝ᵥ tmz M z *ᵥ co y)))

/-- The quadratic form as a sum over pairs. -/
lemma tmz_sum (M : Site → Matrix (Fin 2) (Fin 2) ℝ) (z : κ → Site) (y : κ → Plane) :
    co y ⬝ᵥ tmz M z *ᵥ co y = ∑ i, ∑ j, bf (M (z i - z j)) (y i) (y j) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, Finset.mul_sum, bf]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp only [co, tmz]; ring

lemma continuous_quad (M : Site → Matrix (Fin 2) (Fin 2) ℝ) (z : κ → Site) :
    Continuous fun y : κ → Plane => co y ⬝ᵥ tmz M z *ᵥ co y := by
  have h := continuous_co (κ := κ)
  simp only [dotProduct, mulVec]
  exact continuous_finsetSum _ fun p _ => ((continuous_apply p).comp h).mul
    (continuous_finsetSum _ fun q _ => continuous_const.mul ((continuous_apply q).comp h))

lemma measurable_eq (M : Site → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) (z : κ → Site) :
    Measurable fun y : κ → Plane => ENNReal.ofReal (Real.exp (-(t / 2) * (co y ⬝ᵥ tmz M z *ᵥ co y))) :=
  (Real.measurable_exp.comp ((continuous_quad M z).measurable.const_mul _)).ennreal_ofReal

lemma Iq_congr {κ' : Type} [Fintype κ'] (M : Site → Matrix (Fin 2) (Fin 2) ℝ) (D : Set Plane) (t : ℝ)
    {z : κ → Site} {z' : κ' → Site} (e : κ ≃ κ') (h : ∀ i, z' (e i) = z i) : Iq M D t z = Iq M D t z' := by
  classical
  unfold Iq
  have h0 := (volume_measurePreserving_piCongrLeft (fun _ : κ' => Plane) e)
  have h1 := h0.setLIntegral_comp_preimage_emb
    (MeasurableEquiv.piCongrLeft (fun _ : κ' => Plane) e).measurableEmbedding
    (fun y => ENNReal.ofReal (Real.exp (-(t / 2) * (co y ⬝ᵥ tmz M z' *ᵥ co y)))) {x : κ' → Plane | ∀ i, x i ∈ D}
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
  rw [tmz_sum, tmz_sum]
  congr 3
  set u := (MeasurableEquiv.piCongrLeft (fun _ : κ' => Plane) e) x with hu
  have key : ∀ g : κ' → κ' → ℝ, ∑ i, ∑ j, g i j = ∑ i, ∑ j, g (e i) (e j) := fun g =>
    (e.sum_comp fun i => ∑ j, g i j).symm.trans (Finset.sum_congr rfl fun i _ => (e.sum_comp fun j => g (e i) j).symm)
  rw [key]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hu, hv, hv, h, h]

lemma Iq_shift (M : Site → Matrix (Fin 2) (Fin 2) ℝ) (D : Set Plane) (t : ℝ) (z : κ → Site) (a : Site) :
    Iq M D t (fun i => z i + a) = Iq M D t z := by
  unfold Iq tmz
  simp only [add_sub_add_right_eq_sub]

/-- Change of sign of some of the displacements. -/
lemma flip_mp (p : κ → Prop) [DecidablePred p] :
    MeasurePreserving (fun y : κ → Plane => fun i => if p i then -y i else y i) := by
  have := volume_preserving_pi (α' := fun _ : κ => Plane) (β' := fun _ : κ => Plane)
    (f := fun i => if p i then fun v => -v else fun v => v) fun i => by
      split_ifs
      · exact Measure.measurePreserving_neg _
      · exact MeasurePreserving.id _
  convert this using 2 with y
  funext i
  split_ifs <;> rfl

/-- **Jensen's inequality for a change of sign.** -/
theorem Iq_split (M : Site → Matrix (Fin 2) (Fin 2) ℝ) {D : Set Plane} (hD : MeasurableSet D)
    (hs : ∀ v ∈ D, -v ∈ D) (t : ℝ) (z : κ → Site) (p : κ → Prop) [DecidablePred p] :
    Iq M D t (fun i : {i // p i} => z i) * Iq M D t (fun i : {i // ¬ p i} => z i) ≤ Iq M D t z := by
  classical
  set f : (κ → Plane) → κ → Plane := fun y i => if p i then -y i else y i with hf
  set B : Set (κ → Plane) := {y | ∀ i, y i ∈ D} with hB
  set E : (κ → Plane) → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (-(t / 2) * (co y ⬝ᵥ tmz M z *ᵥ co y))) with hE
  have hfp := flip_mp p
  have hBm : MeasurableSet B := measurableSet_pi hD
  have hfB : f ⁻¹' B = B := by
    ext y
    simp only [hB, hf, Set.mem_preimage, Set.mem_ofPred_eq]
    refine forall_congr' fun i => ?_
    split_ifs
    · exact ⟨fun h => by simpa using hs _ h, hs _⟩
    · rfl
  have h1 : Iq M D t z = ∫⁻ y in B, E (f y) := by
    have := hfp.setLIntegral_comp_preimage hBm (measurable_eq M t z)
    rw [show (fun y : κ → Plane => fun i => if p i then -y i else y i) = f from rfl, hfB] at this
    exact this.symm
  set E₁ : ({i // p i} → Plane) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (Real.exp (-(t / 2) * (co y ⬝ᵥ tmz M (fun i : {i // p i} => z i) *ᵥ co y))) with hE₁
  set E₂ : ({i // ¬ p i} → Plane) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (Real.exp (-(t / 2) * (co y ⬝ᵥ tmz M (fun i : {i // ¬ p i} => z i) *ᵥ co y))) with hE₂
  -- pointwise inequality
  have h2 : ∀ y, 2 * (E₁ (fun i => y i) * E₂ (fun i => y i)) ≤ E y + E (f y) := fun y => by
    simp only [hE, hE₁, hE₂]
    rw [tmz_sum, tmz_sum, tmz_sum, tmz_sum]
    set b : κ → κ → ℝ := fun i j => bf (M (z i - z j)) (y i) (y j) with hb
    have e1 : ∀ i j, bf (M (z i - z j)) (f y i) (f y j) =
        (if p i then -1 else 1) * ((if p j then -1 else 1) * b i j) := fun i j => by
      simp only [hb, hf, bf_eq]
      split_ifs <;> (try simp only [PiLp.neg_apply]) <;> ring
    have e2 : ∑ i, ∑ j, b i j = (∑ i : {i // p i}, ∑ j : {j // p j}, b i j + ∑ i : {i // p i}, ∑ j : {j // ¬ p j}, b i j) +
        (∑ i : {i // ¬ p i}, ∑ j : {j // p j}, b i j + ∑ i : {i // ¬ p i}, ∑ j : {j // ¬ p j}, b i j) := by
      rw [← Fintype.sum_subtype_add_sum_subtype p, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ => (Fintype.sum_subtype_add_sum_subtype p _).symm
    have e3 : ∑ i, ∑ j, bf (M (z i - z j)) (f y i) (f y j) =
        (∑ i : {i // p i}, ∑ j : {j // p j}, b i j - ∑ i : {i // p i}, ∑ j : {j // ¬ p j}, b i j) +
        (-∑ i : {i // ¬ p i}, ∑ j : {j // p j}, b i j + ∑ i : {i // ¬ p i}, ∑ j : {j // ¬ p j}, b i j) := by
      simp only [e1]
      rw [← Fintype.sum_subtype_add_sum_subtype p, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Fintype.sum_subtype_add_sum_subtype p]
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => by rw [ite_eq_left i.2, ite_eq_left j.2]; ring
        · exact Finset.sum_congr rfl fun j _ => by rw [ite_eq_left i.2, ite_eq_right j.2]; ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Fintype.sum_subtype_add_sum_subtype p, ← Finset.sum_neg_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => by rw [ite_eq_right i.2, ite_eq_left j.2]; ring
        · exact Finset.sum_congr rfl fun j _ => by rw [ite_eq_right i.2, ite_eq_right j.2]; ring
    rw [e2, e3]
    change 2 * (ENNReal.ofReal (Real.exp (-(t / 2) * ∑ i : {i // p i}, ∑ j : {j // p j}, b i j)) *
      ENNReal.ofReal (Real.exp (-(t / 2) * ∑ i : {i // ¬ p i}, ∑ j : {j // ¬ p j}, b i j))) ≤ _
    generalize ∑ i : {i // p i}, ∑ j : {j // p j}, b i j = a₁
    generalize ∑ i : {i // p i}, ∑ j : {j // ¬ p j}, b i j = a₂
    generalize ∑ i : {i // ¬ p i}, ∑ j : {j // p j}, b i j = a₃
    generalize ∑ i : {i // ¬ p i}, ∑ j : {j // ¬ p j}, b i j = a₄
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    set X := Real.exp (-(t / 2) * (a₁ + a₄) / 2) with hX
    set Y := Real.exp (-(t / 2) * (a₂ + a₃) / 2) with hY
    have h3 : 0 < Y := Real.exp_pos _
    have h4 : Real.exp (-(t / 2) * a₁) * Real.exp (-(t / 2) * a₄) = X * X := by
      rw [hX, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h5 : Real.exp (-(t / 2) * (a₁ + a₂ + (a₃ + a₄))) = X * X * (Y * Y) := by
      rw [hX, hY, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h6 : Real.exp (-(t / 2) * (a₁ - a₂ + (-a₃ + a₄))) = X * X * (Y⁻¹ * Y⁻¹) := by
      rw [hX, hY, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [h4, h5, h6]
    have h7 : 2 ≤ Y * Y + Y⁻¹ * Y⁻¹ := by
      have : Y * Y⁻¹ = 1 := mul_inv_cancel₀ h3.ne'
      nlinarith [sq_nonneg (Y - Y⁻¹)]
    nlinarith [mul_self_nonneg X]
  -- the product formula
  have h3 : ∫⁻ y in B, E₁ (fun i => y i) * E₂ (fun i => y i) =
      Iq M D t (fun i : {i // p i} => z i) * Iq M D t (fun i : {i // ¬ p i} => z i) := by
    have h := volume_preserving_piEquivPiSubtypeProd (fun _ : κ => Plane) p
    have h1 := h.setLIntegral_comp_preimage_emb
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => Plane) p).measurableEmbedding
      (fun z => E₁ z.1 * E₂ z.2) ({y | ∀ i, y i ∈ D} ×ˢ {y | ∀ i, y i ∈ D})
    have hpre : (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => Plane) p) ⁻¹'
        ({y | ∀ i, y i ∈ D} ×ˢ {y | ∀ i, y i ∈ D}) = B := by
      ext y
      constructor
      · intro hy i
        by_cases hi : p i
        · exact hy.1 ⟨i, hi⟩
        · exact hy.2 ⟨i, hi⟩
      · exact fun hy => ⟨fun i => hy i, fun i => hy i⟩
    rw [hpre] at h1
    refine h1.trans ?_
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact lintegral_prod_mul (measurable_eq M t _).aemeasurable (measurable_eq M t _).aemeasurable
  rw [← h3]
  have h4 : 2 * ∫⁻ y in B, E₁ (fun i => y i) * E₂ (fun i => y i) ≤ 2 * Iq M D t z := by
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    refine (lintegral_mono h2).trans (le_of_eq ?_)
    rw [lintegral_add_left (measurable_eq M t z), ← h1, two_mul]
    rfl
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h4

end

/-! ### Finite sets of sites -/

/-- The integral for a finite set of sites. -/
noncomputable def IqA (M : Site → Matrix (Fin 2) (Fin 2) ℝ) (D : Set Plane) (t : ℝ) (A : Finset Site) : ℝ≥0∞ :=
  Iq M D t (Subtype.val : A → Site)

section
variable (M : Site → Matrix (Fin 2) (Fin 2) ℝ) {D : Set Plane} (hD : MeasurableSet D) (hs : ∀ v ∈ D, -v ∈ D) (t : ℝ)

include hD hs

lemma IqA_union {A B : Finset Site} (h : Disjoint A B) : IqA M D t A * IqA M D t B ≤ IqA M D t (A ∪ B) := by
  have h1 := Iq_split M hD hs t (Subtype.val : ↥(A ∪ B) → Site) fun v => v.1 ∈ A
  refine le_trans (le_of_eq ?_) h1
  unfold IqA
  congr 1
  · refine Iq_congr M D t ⟨fun v => ⟨⟨v.1, Finset.mem_union_left _ v.2⟩, v.2⟩, fun v => ⟨v.1.1, v.2⟩,
      fun v => rfl, fun v => rfl⟩ fun v => rfl
  · refine Iq_congr M D t ⟨fun v => ⟨⟨v.1, Finset.mem_union_right _ v.2⟩, fun h' =>
      Finset.disjoint_left.mp h h' v.2⟩, fun v => ⟨v.1.1, (Finset.mem_union.mp v.1.2).resolve_left v.2⟩,
      fun v => rfl, fun v => rfl⟩ fun v => rfl

lemma IqA_biUnion {ι : Type*} [DecidableEq ι] (T : Finset ι) (A : ι → Finset Site)
    (h : (T : Set ι).PairwiseDisjoint A) : ∏ i ∈ T, IqA M D t (A i) ≤ IqA M D t (T.biUnion A) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.biUnion_empty]
    unfold IqA Iq
    have : {y : ↥(∅ : Finset Site) → Plane | ∀ i, y i ∈ D} = univ := by
      ext y; simp
    rw [this, Measure.restrict_univ]
    have h1 : ∀ y : ↥(∅ : Finset Site) → Plane, co y ⬝ᵥ tmz M Subtype.val *ᵥ co y = 0 := fun y => by
      rw [tmz_sum]; exact Finset.sum_eq_zero fun i _ => absurd i.2 (Finset.notMem_empty _)
    simp_rw [h1]
    rw [lintegral_const]
    have : volume (univ : Set (↥(∅ : Finset Site) → Plane)) = 1 := by
      rw [volume_pi, Measure.pi_of_empty (x := fun i => absurd i.2 (Finset.notMem_empty _))]; simp
    rw [this]; simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.biUnion_insert]
    refine (mul_le_mul_right (ih (h.subset (by exact_mod_cast Finset.subset_insert a T))) _).trans
      (IqA_union M hD hs t ?_)
    rw [Finset.disjoint_biUnion_right]
    exact fun i hi => h (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) fun e => ha (e ▸ hi)

omit hD hs in
lemma IqA_image (A : Finset Site) (a : Site) : IqA M D t (A.image (· + a)) = IqA M D t A := by
  unfold IqA
  rw [← Iq_shift M D t (Subtype.val : A → Site) a]
  symm
  refine Iq_congr M D t (Equiv.ofBijective (fun v : A => (⟨v.1 + a, Finset.mem_image_of_mem _ v.2⟩ :
    ↥(A.image (· + a)))) ⟨fun v w h => ?_, fun w => ?_⟩) fun v => rfl
  · exact Subtype.ext (add_right_cancel (congrArg Subtype.val h))
  · obtain ⟨v, hv, h⟩ := Finset.mem_image.mp w.2
    exact ⟨⟨v, hv⟩, Subtype.ext h⟩

end

end LJ.Low