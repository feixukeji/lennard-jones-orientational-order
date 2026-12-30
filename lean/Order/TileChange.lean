import Order.TileScale

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned

lemma shift_charge {ι : Type} (I J S : Finset ι) (e : Equiv.Perm ι) (f : ι → ℝ)
    (subset : ∀ i ∈ J, e i ∈ I)
    (inner : ∀ i ∈ I, e.symm i ∉ J → i ∈ S)
    {B : ℝ} (hn : 0 ≤ B) (h : ∀ i ∈ S, f i ≤ B) :
    (∑ i ∈ I, f i) ≤ (∑ j ∈ J, f (e j)) + ∑ _ ∈ S, B := by
  have sub : J.image e ⊆ I := image_subset_iff.mpr subset
  have rest : I \ J.image e ⊆ S := by
    intro i hi
    obtain ⟨mem, miss⟩ := mem_sdiff.mp hi
    exact inner i mem fun hj => miss (mem_image.mpr ⟨e.symm i, hj, e.apply_symm_apply i⟩)
  rw [← sum_sdiff sub, sum_image e.injective.injOn, add_comm]
  refine add_le_add le_rfl ?_
  exact (sum_le_sum fun i hi => h i (rest hi)).trans
    (sum_le_sum_of_subset_of_nonneg rest fun _ _ _ => hn)

end Orient.Vib.Pinned
