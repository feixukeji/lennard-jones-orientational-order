import Order.BlockGrid

noncomputable section
open LJ Finset
open scoped RealInnerProductSpace Classical
namespace Orient.Vib.Block
open Concrete Swap.Str

private lemma projection_inner {n s : ℕ} (hs : 0 < s) (div : s ∣ n) (P Q : Patch)
    (constant : ∀ v, ∀ w ∈ cell s v, Q w = Q v) :
    (∑ w ∈ square n, ⟪P w, Q w⟫) = ∑ w ∈ square n, ⟪proj s P w, Q w⟫ := by
  rw [← sub_eq_zero, ← sum_sub_distrib, ← (partition hs div).sum]
  refine sum_eq_zero fun D m => ?_
  obtain ⟨v, _, rfl⟩ := mem_image.mp m
  have hc : ((cell s v).card : ℝ) ≠ 0 := by rw [cell_card]; positivity
  calc
    _ = ∑ w ∈ cell s v, ⟪P w - proj s P v, Q v⟫ := by
      refine sum_congr rfl fun w hw => ?_
      rw [inner_sub_left, on_cell hs P hw, constant v w hw]
    _ = 0 := by
      rw [← sum_inner, sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
        proj, Concrete.mean, smul_inv_smul₀ hc, sub_self, inner_zero_left]

private lemma split_of_inner {n : ℕ} {P Q : Patch}
    (h : (∑ w ∈ square n, ⟪P w, Q w⟫) = ∑ w ∈ square n, ⟪Q w, Q w⟫) :
    mass₂ (square n) P = mass₂ (square n) Q + mass₂ (square n) (P-Q) := by
  simp only [mass₂, Pi.sub_apply, norm_sub_sq_real, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, h, real_inner_self_eq_norm_sq]
  ring

theorem projection_energy {n s : ℕ} (hs : 0 < s) (div : s ∣ n) (P : Patch) :
    mass₂ (square n) P = mass₂ (square n) (proj s P) + mass₂ (square n) (P-proj s P) := by
  exact split_of_inner (projection_inner hs div P (proj s P) (fun _ _ => on_cell hs P))

theorem power_split {n s t : ℕ} (hs : 0 < s) (ht : 0 < t) (div : s ∣ t) (big : t ∣ n)
    (P : Patch) :
    mass₂ (square n) (proj s P) =
      mass₂ (square n) (proj t P) + mass₂ (square n) (proj s P-proj t P) := by
  have fine := projection_inner hs (div.trans big) P (proj t P)
    (fun v _ hw => on_cell ht P (cell_nested hs div ht v hw))
  have coarse := projection_inner ht big P (proj t P) (fun _ _ => on_cell ht P)
  exact split_of_inner (fine.symm.trans coarse)

end Orient.Vib.Block
