import Order.MarkWeights

noncomputable section
open LJ Finset Function
open scoped Classical
namespace Orient.Vib

private lemma extended_root {r s : ℕ} {j : Fin (r+1) → Fin (s+1)}
    (hj : Injective j) (h0 : j 0 = 0)
    {f : Fin (r+1) → Fin (r+1)} {F : Fin (s+1) → Fin (s+1)}
    (good : ∀ i, (i.val = 0 → f i = i) ∧ (f^[r+1] i).val = 0)
    (step : ∀ i, F (j i) = j (f i)) (extra : ∀ k ∉ Set.range j, F k ∈ Set.range j) :
    ∀ k, (k.val = 0 → F k = k) ∧ (F^[s+1] k).val = 0 := by
  have f0 := (good 0).1 rfl
  have F0 : F 0 = 0 := by simpa only [f0,h0] using step 0
  have sc : Semiconj j f F := fun i => (step i).symm
  have hit (i) (n : ℕ) (hn : r+1 ≤ n) : F^[n] (j i) = 0 := by
    rw [← sc.iterate_right n i,← Nat.sub_add_cancel hn,iterate_add_apply,
      show f^[r+1] i = 0 from Fin.ext (good i).2,iterate_fixed f0,h0]
  intro k
  refine ⟨fun hk => by rw [show k = 0 from Fin.ext hk,F0],?_⟩
  suffices F^[s+1] k = 0 by rw [this]; rfl
  by_cases hk : k ∈ Set.range j
  · obtain ⟨i,rfl⟩ := hk
    exact hit i _ (by simpa using Fintype.card_le_of_injective j hj)
  -- A vertex outside the image has one extra step to enter the original tree.
  obtain ⟨i,hi⟩ := extra k hk
  have lt := Fintype.card_lt_of_injective_of_notMem j hj hk
  simp only [Fintype.card_fin] at lt
  rw [iterate_succ_apply,← hi]
  exact hit i _ (by omega)

theorem extra_mark {r s : ℕ} (x : Fin (r+1) → Plane) (y : Fin (s+1) → Plane)
    (j : Fin (r+1) → Fin (s+1)) (hj : Injective j) (h0 : j 0 = 0)
    (e : ∀ i, y (j i) = x i) (cover : ∀ k, ∃ i, y k = x i) :
    markWeight x ≤ ((r:ℝ)+1)^(r+1) * markWeight y := by
  choose g hg using cover
  calc
    markWeight x ≤ ∑ _ : Fin (r+1) → Fin (r+1), markWeight y := by
      apply sum_le_sum
      intro f _
      split
      swap
      · exact markWeight_nn y
      next good =>
        let F := Function.extend j (j ∘ f) (j ∘ g)
        have step (i) : F (j i) = j (f i) := hj.extend_apply _ _ _
        have off (k) (hk : k ∉ Set.range j) : F k = j (g k) := extend_apply' _ _ _ hk
        have root := extended_root hj h0 good step (fun k hk => ⟨g k,(off k hk).symm⟩)
        unfold markWeight
        refine le_trans ?_ (single_le_sum ?_ (mem_univ F))
        · rw [ite_eq_left root]
          apply le_of_eq
          refine Fintype.prod_of_injective j hj _ _ ?_ ?_
          · intro k hk
            simp [off k hk,e,← hg k]
          intro i
          have zero : (j i).val = 0 ↔ i.val = 0 := by
            change (j i).val = (0 : Fin (s+1)).val ↔ i.val = (0 : Fin (r+1)).val
            rw [← h0,← Fin.ext_iff,← Fin.ext_iff,hj.eq_iff]
          simp only [step,e,zero]
        intro t _
        split
        · exact prod_nonneg fun _ _ => by split <;> positivity
        exact le_rfl
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,
        Nat.cast_pow,Nat.cast_succ]

end Orient.Vib
