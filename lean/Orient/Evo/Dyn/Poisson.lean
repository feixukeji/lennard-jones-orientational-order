import Orient.Evo.Dyn.Marked

/-! The binomial identity in §8.1 with the counting measure on all active
colours. No separation of the two spatial regions is imposed. -/
noncomputable section
open LJ LJ.Local LJ.Exp MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Evo.Dyn

variable {k : ℕ} {F : Cloud → Cloud → ℝ≥0∞}

lemma labelled_split (h : Joint k F) (n : ℕ) (A : Set Plane) :
    labelled k (Fin n) A (fun X => ∑ D ∈ X.powerset, F (X \ D) D) =
      ∑ s : Finset (Fin n), labelled k (Fin s.card) A fun C =>
        labelled k (Fin (n-s.card)) A (F C) := by
  unfold labelled
  have e := lintegral_congr_ae (μ := volume.restrict (lb (Fin n) A))
    (f := total k (fun X => ∑ D ∈ X.powerset, F (X \ D) D))
    (g := fun x => ∑ s : Finset (Fin n), sectionSum k F s x)
    ((ae_restrict_of_ae (ae_injective n)).mono fun _ hx => sum_subsets hx)
  rw [e,lintegral_finsetSum _ (fun s _ => h.meas_sectionSum s)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [split_sector h,labelled_card k s,Fintype.card_coe]
  have t : Fintype.card {i // i ∉ s} = n-s.card := by
    rw [Fintype.card_subtype_compl]; simp
  have eq : {i // i ∉ s} ≃ Fin (n-s.card) :=
    Fintype.equivFinOfCardEq t
  exact congrArg (labelled k (Fin s.card) A) (funext fun C => labelled_congr eq (F C))

lemma inverse_factorial {n l : ℕ} (hl : l ≤ n) :
    (n.factorial:ℝ≥0∞)⁻¹ * n.choose l =
      (l.factorial:ℝ≥0∞)⁻¹ * ((n-l).factorial:ℝ≥0∞)⁻¹ := by
  have e : (n.choose l:ℝ≥0∞) * (l.factorial * (n-l).factorial) = n.factorial := by
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hl
  have z (m : ℕ) : (m.factorial:ℝ≥0∞) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [← ENNReal.mul_inv (Or.inl (z _)) (Or.inr (z _))]
  apply ENNReal.eq_inv_of_mul_eq_one_left
  rw [mul_assoc,e,ENNReal.inv_mul_cancel (z _) (ENNReal.natCast_ne_top _)]

lemma binomial (d : ℕ → ℕ → ℝ≥0∞) :
    ∑' n : ℕ, (n.factorial:ℝ≥0∞)⁻¹ * ∑ s : Finset (Fin n), d s.card (n-s.card) =
    ∑' l : ℕ, ∑' m : ℕ, (l.factorial:ℝ≥0∞)⁻¹ * ((m.factorial:ℝ≥0∞)⁻¹ * d l m) := by
  let g := fun l m : ℕ => (l.factorial:ℝ≥0∞)⁻¹ * ((m.factorial:ℝ≥0∞)⁻¹ * d l m)
  rw [← ENNReal.tsum_prod (f := g),
    ← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq,ENNReal.tsum_sigma']
  refine tsum_congr fun n => ?_
  rw [tsum_fintype]
  change _ = ∑ z : Finset.antidiagonal n, g z.val.1 z.val.2
  rw [Finset.sum_coe_sort (Finset.antidiagonal n) (fun z => g z.1 z.2)]
  have b := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin n)))
    (fun l => d l (n-l))
  rw [Finset.powerset_univ,Finset.card_univ,Fintype.card_fin] at b
  change _ * (∑ s : Finset (Fin n), d s.card (n-s.card)) =
    ∑ z ∈ Finset.antidiagonal n, g z.1 z.2
  rw [b,Finset.mul_sum,Finset.Nat.sum_antidiagonal_eq_sum_range_succ g]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [nsmul_eq_mul,← mul_assoc,inverse_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)),
    mul_assoc]

theorem integrate_split (h : Joint k F) (A : Set Plane) :
    integrate k A (fun X => ∑ D ∈ X.powerset, F (X \ D) D) =
      integrate k A (fun C => integrate k A (F C)) := by
  let d := fun l m : ℕ => labelled k (Fin l) A fun C => labelled k (Fin m) A (F C)
  have e (l : ℕ) :
      labelled k (Fin l) A (fun C => integrate k A (F C)) =
        ∑' m : ℕ, (m.factorial:ℝ≥0∞)⁻¹ * d l m := by
    have t (x : Fin l → Plane) :
        total k (fun C => integrate k A (F C)) x =
          ∑' m : ℕ, (m.factorial:ℝ≥0∞)⁻¹ * total k (fun C => labelled k (Fin m) A (F C)) x := by
      simp only [total,Finset.mul_sum]
      conv_rhs => arg 1; ext m; rw [← tsum_fintype (L := .unconditional _)]
      rw [ENNReal.tsum_comm,tsum_fintype]
      rfl
    unfold labelled
    simp only [t]
    rw [lintegral_tsum (fun m =>
      ((h.outer A (Fin m) (ι := Fin l)).const_mul (m.factorial:ℝ≥0∞)⁻¹).aemeasurable)]
    refine tsum_congr fun m => ?_
    rw [lintegral_const_mul _ (h.outer A (Fin m))]
    rfl
  change (∑' n : ℕ, (n.factorial:ℝ≥0∞)⁻¹ *
    labelled k (Fin n) A (fun X => ∑ D ∈ X.powerset, F (X \ D) D)) =
    ∑' n : ℕ, (n.factorial:ℝ≥0∞)⁻¹ * labelled k (Fin n) A (fun C => integrate k A (F C))
  simp only [labelled_split h,e,← ENNReal.tsum_mul_left]
  exact binomial d

end Orient.Evo.Dyn
