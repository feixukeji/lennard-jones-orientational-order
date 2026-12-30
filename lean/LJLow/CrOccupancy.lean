import LJLow.CrCount

/-! # Total local occupancy seen by a separated set of active sites -/

open Set Filter Topology
namespace LJ.Low
open LJ LowStatement

variable {N : ℕ} {S : Finset Site} {ℓ : ℝ} {x : Mob N}

lemma hex_mobile_far (hl : 0 < ℓ) (hi : Function.Injective (atTag (S := S) ℓ x))
    {i : Fin N} (h : i ∉ offHex ℓ S x) {j : Tag S N} (hne : Sum.inl i ≠ j) :
    9/10 * ℓ ≤ ‖x i - atTag ℓ x j‖ := by
  have hh := not_not.mp (mt mem_offHex.mpr h)
  rw [norm_sub_rev]
  have he : atTag ℓ x j ≠ x i := fun he => hne (hi (a₁ := .inl i) he.symm)
  exact (hh.sep hl (by rw [← tag_range]; exact ⟨j,rfl⟩) he).le

lemma patch_occupancy (hl : 0 < ℓ) (d : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset Site) (N : ℕ) (x : Mob N), Function.Injective (atTag (S := S) ℓ x) →
    ∀ T : Finset (Fin N), Separated (8/10 * ℓ) x T →
    (∑ i ∈ T, ((nearTags hl S x (x i) d).card : ℝ)) ≤ K * ((T.card : ℝ) + (offHex ℓ S x).card) := by
  classical
  obtain ⟨K,hK⟩ := sep_ball (show 0 < 8/10 * ℓ by positivity) d
  refine ⟨K,Nat.cast_nonneg _,fun S N x hi T ht => ?_⟩
  let B := (offHex ℓ S x).map (Function.Embedding.inl : Fin N ↪ Tag S N)
  let W := fun i => nearTags hl S x (x i) d
  have hs : ∀ j ∉ B, ∀ k ∉ B, j ≠ k → 8/10 * ℓ ≤ ‖atTag ℓ x j - atTag ℓ x k‖ := by
    rintro (i | p) hi' (j | q) hj hne
    · have hf := hex_mobile_far hl hi (i := i) (fun h => hi' (Finset.mem_map.mpr ⟨i,h,rfl⟩)) hne
      exact (show 8/10 * ℓ ≤ 9/10 * ℓ by linarith).trans hf
    · have hf := hex_mobile_far hl hi (i := i) (fun h => hi' (Finset.mem_map.mpr ⟨i,h,rfl⟩)) hne
      exact (show 8/10 * ℓ ≤ 9/10 * ℓ by linarith).trans hf
    · rw [norm_sub_rev]
      have hf := hex_mobile_far hl hi (i := j) (fun h => hj (Finset.mem_map.mpr ⟨j,h,rfl⟩)) (Ne.symm hne)
      exact (show 8/10 * ℓ ≤ 9/10 * ℓ by linarith).trans hf
    · have hne' : p.1 ≠ q.1 := fun h => hne (congrArg Sum.inr (Subtype.ext h))
      have h := norm_triPoint_pos hl (sub_ne_zero.mpr hne')
      rw [triPoint_sub'] at h
      exact (show 8/10 * ℓ ≤ ℓ by linarith).trans h
  have hg : ∀ i, ((W i \ B).card : ℝ) ≤ K := by
    intro i
    exact_mod_cast hK (W i \ B) (atTag ℓ x) (x i)
      (fun j hj k hk h => hs j (Finset.mem_sdiff.mp hj).2 k (Finset.mem_sdiff.mp hk).2 h)
      (fun _ hj => mem_nearTags.mp (Finset.mem_sdiff.mp hj).1)
  have hc : ∀ j ∈ B, (∑ i ∈ T, if j ∈ W i then (1:ℝ) else 0) ≤ (K:ℝ) := by
    intro j _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hK (T.filter fun i => j ∈ W i) x (atTag ℓ x j)
      (fun i hi i' hi' h => ht i (Finset.mem_filter.mp hi).1 i' (Finset.mem_filter.mp hi').1 h)
      (fun i hi => by rw [norm_sub_rev]; exact mem_nearTags.mp (Finset.mem_filter.mp hi).2)
  have hi' : ∀ i ∈ T, ((W i).card : ℝ) ≤ K + ∑ j ∈ B, if j ∈ W i then (1:ℝ) else 0 := by
    intro i _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h1 : B.filter (· ∈ W i) = W i ∩ B := by ext; simp [and_comm]
    rw [h1, ← Finset.card_sdiff_add_card_inter (W i) B, Nat.cast_add]
    exact add_le_add_left (hg i) _
  refine (Finset.sum_le_sum hi').trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := T) (t := B)]
  refine (add_le_add le_rfl (Finset.sum_le_card_nsmul _ _ _ hc)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, show B.card = (offHex ℓ S x).card by simp [B]]
  ring

end LJ.Low
