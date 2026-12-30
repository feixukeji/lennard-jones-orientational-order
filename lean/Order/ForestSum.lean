import Orient.Thin.Leaf

/-! Discrete counterpart of tree integration, allowing a missing edge
and a label space shared by all the vertices. -/
noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Vib

-- Exchange one coordinate with a spare label, keeping the assignment space fixed.
private lemma sum_update_label {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A]
    (i : ι) (F : (ι → A) → ℝ) :
    (Fintype.card A : ℝ) * (∑ x, F x) = ∑ x : ι → A, ∑ a : A, F (Function.update x i a) := by
  let swap := fun t : (ι → A) × A => (Function.update t.1 i t.2, t.1 i)
  have inv : Function.Involutive swap := by
    rintro ⟨x,a⟩
    simp [swap, Function.update_idem]
  let e : Equiv.Perm ((ι → A) × A) := ⟨swap, swap, inv, inv⟩
  have h := Equiv.sum_comp e (fun t => F t.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h
  exact h.symm

theorem forest_sum {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
    (f : ι → ι) (B : Finset ι) (exit : Thin.Cluster.Exit f B)
    (K : ι → A → A → ℝ) (hn : ∀ i x y, 0 ≤ K i x y)
    (C : ℝ) (hc : 0 ≤ C) (row : ∀ i ∈ B, ∀ y, ∑ x, K i x y ≤ C) :
    (∑ x : ι → A, ∏ i ∈ B, K i (x i) (x (f i))) ≤
      (Fintype.card A : ℝ)^(Fintype.card ι - B.card) * C^B.card := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl | hb
    · simp
    obtain ⟨i,hi,hl⟩ := Thin.Cluster.leaf exit hb
    have sub := erase_subset i B
    have exit' : Thin.Cluster.Exit f (B.erase i) := fun T ht => exit T (ht.trans sub)
    have rest := ih _ (erase_ssubset hi) exit' (fun j hj => row j (sub hj))
    have split (x : ι → A) (a : A) :
        (∏ j ∈ B, K j (Function.update x i a j) (Function.update x i a (f j))) =
          K i a (x (f i)) * ∏ j ∈ B.erase i, K j (x j) (x (f j)) := by
      rw [← mul_prod_erase _ _ hi, Function.update_self, Function.update_of_ne (hl i hi)]
      refine congrArg _ (prod_congr rfl fun j hj => ?_)
      rw [Function.update_of_ne (mem_erase.mp hj).1, Function.update_of_ne (hl j (sub hj))]
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card A : ℝ))
    rw [sum_update_label i]
    calc
      _ ≤ C * (∑ x : ι → A, ∏ j ∈ B.erase i, K j (x j) (x (f j))) := by
        rw [mul_sum]
        refine sum_le_sum fun x _ => ?_
        simp_rw [split]
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (row i hi _) (prod_nonneg fun _ _ => hn _ _ _)
      _ ≤ _ := (mul_le_mul_of_nonneg_left rest hc).trans_eq (by
        have size := card_erase_add_one hi
        have bound := card_le_univ B
        have powC : C^B.card = C^(B.erase i).card * C := by rw [← size, pow_succ]
        rw [show Fintype.card ι - (B.erase i).card = Fintype.card ι - B.card + 1 by omega,
          pow_succ, powC]
        ac_rfl)

end Orient.Vib
