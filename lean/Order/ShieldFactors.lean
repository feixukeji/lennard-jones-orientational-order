import Orient.Vib.Mod.Line

/-! A representation of the square root in the shield by one factor
per unordered pair. It does not depend on the field. -/
noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

private lemma pair_factors (T : Finset Lattice) :
    ∃ S : Finset (Lattice × Lattice),
      (∀ e ∈ S, e.1 ∈ T ∧ e.2 ∈ T ∧ e.1 ≠ e.2) ∧
      ∀ g : Lattice → Lattice → ℝ, (∀ i j, g i j = g j i) → (∀ i j, 0 ≤ g i j) →
        √(∏ i ∈ T, ∏ j ∈ T.erase i, g i j) = ∏ e ∈ S, g e.1 e.2 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert v T hv ih =>
    obtain ⟨S, mem, factors⟩ := ih
    have disj : Disjoint (({v} : Finset Lattice) ×ˢ T) S := by
      refine disjoint_left.mpr fun e h m => ?_
      have eq := mem_singleton.mp (mem_product.mp h).1
      exact hv (eq ▸ (mem e m).1)
    refine ⟨(({v} : Finset Lattice) ×ˢ T) ∪ S, ?_, ?_⟩
    · intro e he
      rcases mem_union.mp he with h | h
      · obtain ⟨a, b⟩ := mem_product.mp h
        rw [mem_singleton.mp a]
        exact ⟨mem_insert_self _ _, mem_insert_of_mem b, (ne_of_mem_of_not_mem b hv).symm⟩
      obtain ⟨a, b, ne⟩ := mem e h
      exact ⟨mem_insert_of_mem a, mem_insert_of_mem b, ne⟩
    intro g symm nn
    have row (i) (hi : i ∈ T) :
        ∏ j ∈ (insert v T).erase i, g i j = g v i * ∏ j ∈ T.erase i, g i j := by
      rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi hv).symm,
        prod_insert (notMem_mono (erase_subset _ _) hv), symm i v]
    have split : (∏ i ∈ insert v T, ∏ j ∈ (insert v T).erase i, g i j) =
        (∏ j ∈ T, g v j)^2 * ∏ i ∈ T, ∏ j ∈ T.erase i, g i j := by
      rw [prod_insert hv, erase_insert hv, prod_congr rfl row, prod_mul_distrib, pow_two, mul_assoc]
    rw [split, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (prod_nonneg fun j _ => nn v j),
      factors g symm nn, prod_union disj, prod_product, prod_singleton]

theorem shield_factors (V : Finset Lattice) :
    ∃ S : Finset (Lattice × Lattice), S.card ≤ (V.card+1)^2 ∧
      (∀ i ∈ S, i.1 ∈ insert 0 V ∧ i.2 ∈ insert 0 V ∧ i.1 ≠ i.2) ∧
      ∀ (a : Params) (z q : Patch), shield a V z q =
        ∏ i ∈ S, cap (a.pairTol*√a.β*‖z i.1-z i.2‖) ‖q i.1-q i.2‖ := by
  obtain ⟨S, mem, factors⟩ := pair_factors (insert 0 V)
  refine ⟨S, ?_, mem, ?_⟩
  · have sub : S ⊆ (insert 0 V) ×ˢ (insert 0 V) :=
      fun e h => mem_product.mpr ⟨(mem e h).1, (mem e h).2.1⟩
    refine (card_le_card sub).trans ?_
    rw [card_product, pow_two]
    exact Nat.mul_le_mul (card_insert_le _ _) (card_insert_le _ _)
  intro a z q
  refine factors (fun i j => cap (a.pairTol * √a.β * ‖z i - z j‖) ‖q i - q j‖) ?_
    (fun _ _ => (step_unit _).1)
  intro i j
  rw [norm_sub_rev (z i), norm_sub_rev (q i)]

end Orient.Vib.Mod
