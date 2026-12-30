import Orient.PerLim

/-! The two-colour Poisson identity. Unlike `lintegral_mQ_union`, both
colours occupy the *same* domain. Each subset of labels occurs once. -/
noncomputable section
open MeasureTheory Set Filter LJ LJ.Local LJ.Exp
open scoped ENNReal
namespace Orient.Thin

def splitPair {k : ℕ} (s : Finset (Fin k)) (x : Fin k → Plane) : Config × Config :=
  (cf (fun i : s => x i),cf (fun i : {i // i ∉ s} => x i))

lemma measurable_splitPair {k : ℕ} (s : Finset (Fin k)) : Measurable (splitPair s) :=
  ((measurable_cf' _).comp (measurable_pi_iff.mpr fun i => measurable_pi_apply i.val)).prodMk
    ((measurable_cf' _).comp (measurable_pi_iff.mpr fun i => measurable_pi_apply i.val))

lemma split_join {k : ℕ} (s : Finset (Fin k)) (x : Fin k → Plane) :
    jn (splitPair s x).1 (splitPair s x).2 = cf x := by
  apply Config.ext'
  ext y
  constructor
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩) <;> exact ⟨i.val,rfl⟩
  · rintro ⟨i,rfl⟩
    by_cases h : i ∈ s
    · exact Or.inr ⟨⟨i,h⟩,rfl⟩
    · exact Or.inl ⟨⟨i,h⟩,rfl⟩

variable {F : Config × Config → ℝ≥0∞} {A : Set Plane}

private lemma split_sector (hF : Measurable F) {k : ℕ} (s : Finset (Fin k)) :
    ∫⁻ x in lb (Fin k) A, F (splitPair s x) =
      lI (Fin s.card) A fun S => lI (Fin (k - s.card)) A fun T => F (S,T) := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k => Plane) (fun i => i ∈ s)
  let G := fun z : (s → Plane) × ({i // i ∉ s} → Plane) => F (cf z.1, cf z.2)
  have hg : Measurable G := hF.comp (((measurable_cf' _).comp measurable_fst).prodMk
    ((measurable_cf' _).comp measurable_snd))
  have h := (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin k => Plane)
    (fun i => i ∈ s)).setLIntegral_comp_preimage_emb e.measurableEmbedding G
    (lb s A ×ˢ lb {i // i ∉ s} A)
  have he : e ⁻¹' (lb s A ×ˢ lb {i // i ∉ s} A) = lb (Fin k) A := by
    ext x
    rw [mem_preimage,mem_prod,mem_lb,mem_lb,mem_lb]
    constructor
    · intro h i
      by_cases hi : i ∈ s
      · exact h.1 ⟨i,hi⟩
      · exact h.2 ⟨i,hi⟩
    · exact fun h => ⟨fun i => h i.val,fun i => h i.val⟩
  have h1 : (∫⁻ x in lb (Fin k) A, F (splitPair s x)) =
      lI s A fun S => lI {i // i ∉ s} A fun T => F (S,T) := by
    rw [← he]
    have hh : (∫⁻ z in lb s A ×ˢ lb {i // i ∉ s} A, G z ∂(volume.prod volume)) =
        lI s A fun S => lI {i // i ∉ s} A fun T => F (S,T) := by
      rw [← Measure.prod_restrict,lintegral_prod _ hg.aemeasurable]
      rfl
    rw [← hh]
    rw [Measure.volume_eq_prod] at h
    convert h <;> rfl
  rw [h1,lI_card,Fintype.card_coe]
  have hc : Fintype.card {i // i ∉ s} = k - s.card := by
    rw [Fintype.card_subtype_compl]; simp
  exact lintegral_congr fun x => by
    change lI {i // i ∉ s} A (fun T => F (cf x,T)) = _
    rw [lI_card,hc]

private lemma colours (D : ℕ → ℕ → ℝ≥0∞) (k : ℕ) :
    (k.factorial : ℝ≥0∞)⁻¹ * ∑ s : Finset (Fin k), D s.card (k-s.card) =
      ∑ p ∈ Finset.antidiagonal k,
        (p.1.factorial : ℝ≥0∞)⁻¹ * ((p.2.factorial : ℝ≥0∞)⁻¹ * D p.1 p.2) := by
  have hs := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin k)))
    (fun j => D j (k-j))
  rw [Finset.powerset_univ,Finset.card_univ,Fintype.card_fin] at hs
  rw [hs,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    (i.factorial : ℝ≥0∞)⁻¹ * ((j.factorial : ℝ≥0∞)⁻¹ * D i j)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h : (k.factorial : ℝ≥0∞)⁻¹ * (k.choose j : ℝ≥0∞) =
      (j.factorial : ℝ≥0∞)⁻¹ * ((k-j).factorial : ℝ≥0∞)⁻¹ := by
    have he : (k.choose j : ℝ≥0∞) * (j.factorial * (k-j).factorial) = k.factorial := by
      rw [← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have p1 : (j.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have p2 : ((k-j).factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (k-j).factorial_ne_zero
    have p3 : (k.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    rw [← ENNReal.mul_inv (Or.inl p1) (Or.inr p2)]
    refine ENNReal.eq_inv_of_mul_eq_one_left ?_
    rw [mul_assoc,he]
    exact ENNReal.inv_mul_cancel p3 (ENNReal.natCast_ne_top _)
  rw [nsmul_eq_mul,← mul_assoc,h,mul_assoc]

theorem split_integral (hF : Measurable F) (A : Set Plane) :
    (∫⁻ z, F z ∂(mQ A).prod (mQ A)) = ∑' k : ℕ, (k.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ x in lb (Fin k) A, ∑ s : Finset (Fin k), F (splitPair s x) := by
  classical
  let D := fun j l : ℕ => lI (Fin j) A fun S => lI (Fin l) A fun T => F (S,T)
  have hinner (S) : (∫⁻ T, F (S,T) ∂mQ A) =
      ∑' l : ℕ, (l.factorial : ℝ≥0∞)⁻¹ * lI (Fin l) A fun T => F (S,T) :=
    lintegral_mQ (hF.comp (measurable_const.prodMk measurable_id))
  have hlm (l : ℕ) : Measurable fun S => lI (Fin l) A fun T => F (S,T) :=
    Measurable.lintegral_prod_right' (f := fun q : Config × (Fin l → Plane) => F (q.1,cf q.2))
      (hF.comp (measurable_fst.prodMk ((measurable_cf l).comp measurable_snd)))
  have hR : (∫⁻ z, F z ∂(mQ A).prod (mQ A)) =
      ∑' j : ℕ, ∑' l : ℕ, (j.factorial : ℝ≥0∞)⁻¹ * ((l.factorial : ℝ≥0∞)⁻¹ * D j l) := by
    rw [lintegral_prod _ hF.aemeasurable,lintegral_mQ hF.lintegral_prod_right']
    refine tsum_congr fun j => ?_
    rw [ENNReal.tsum_mul_left]
    congr 1
    unfold lI
    simp only [hinner]
    have hm (l : ℕ) : Measurable fun x : Fin j → Plane =>
        (l.factorial : ℝ≥0∞)⁻¹ * lI (Fin l) A fun T => F (cf x,T) :=
      ((hlm l).comp (measurable_cf j)).const_mul _
    rw [lintegral_tsum fun l => (hm l).aemeasurable]
    refine tsum_congr fun l => ?_
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by exact_mod_cast l.factorial_ne_zero))]
    rfl
  rw [hR,← ENNReal.tsum_prod (f := fun j l : ℕ =>
    (j.factorial : ℝ≥0∞)⁻¹ * ((l.factorial : ℝ≥0∞)⁻¹ * D j l)),
    ← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun k => ?_
  refine Eq.trans (b := ∑ p ∈ Finset.antidiagonal k,
    (p.1.factorial : ℝ≥0∞)⁻¹ * ((p.2.factorial : ℝ≥0∞)⁻¹ * D p.1 p.2)) ?_ ?_
  · rw [tsum_fintype, ← Finset.sum_coe_sort (Finset.antidiagonal k) fun p =>
      (p.1.factorial : ℝ≥0∞)⁻¹ * ((p.2.factorial : ℝ≥0∞)⁻¹ * D p.1 p.2)]
    rfl
  rw [lintegral_finsetSum _ (f := fun s : Finset (Fin k) => fun x => F (splitPair s x))
    (fun s _ => hF.comp (measurable_splitPair s))]
  simp_rw [split_sector hF]
  exact (colours D k).symm

end Orient.Thin
