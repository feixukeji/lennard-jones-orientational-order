import Order.FlowBootstrapImprove

/-! Extend the working interval by a fixed positive time, using the
margin between the improved bounds and the working bounds. -/
noncomputable section
open LJ Set
namespace Orient.Evo.FlowBootstrap
open StrongFlow

variable {r : Run} {j : ℕ} {p : Period}

private lemma initial (h : Control r j p) : Improved r j p 0 := by
  constructor
  · intro n _ i
    rw [sub_self, abs_zero]
    exact (h.pos n).le
  exact fun n i => (i.start h).trans (le_add_of_nonneg_right (h.pos n).le)

private lemma step (h : Control r j p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ time, Improved r j p s →
      ∀ t ∈ time, |t-s| ≤ δ → working r j p t := by
  obtain ⟨L, hL, lip⟩ := h.uniform
  obtain ⟨m, _, least⟩ := Finset.exists_min_image (Finset.Icc 1 7) (expense r j)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩⟩
  refine ⟨expense r j m / L, div_pos (h.pos m) hL, fun s hs b t ht near => ?_⟩
  have small (n) (i : Index r j p n) : |i.value t - i.value s| ≤ expense r j n := by
    have le := (le_div_iff₀ hL).mp near
    rw [mul_comm] at le
    exact (lip n i s hs t ht).trans (le.trans (least n (Finset.mem_Icc.mpr ⟨i.lo,i.hi⟩)))
  constructor
  · apply h.of_increment ht le_rfl (by decide)
    intro i
    rw [two_mul]
    exact (abs_sub_le _ (i.value s) _).trans (add_le_add (small _ i) (b.1 1 (by decide) i))
  intro n lo hi
  apply h.of_value lo hi
  intro i
  have e := (abs_add_le _ _).trans (add_le_add (small _ i) (b.2 n i))
  rw [sub_add_cancel] at e
  exact e.trans_eq (by ring)

theorem Control.extend (h : Control r j p) : ∀ t ∈ time, working r j p t := by
  obtain ⟨δ, pos, next⟩ := step h
  have stages (m : ℕ) : ∀ t ∈ time, t ≤ (m:ℝ)*δ → working r j p t := by
    induction m with
    | zero =>
      intro t ht le
      refine next 0 (left_mem_Icc.mpr zero_le_one) (initial h) t ht ?_
      rw [sub_zero, abs_of_nonneg ht.1]
      rw [Nat.cast_zero, zero_mul] at le
      exact le.trans pos.le
    | succ m ih =>
      intro t ht le
      let s := min t ((m:ℝ)*δ)
      have st : s ≤ t := min_le_left _ _
      have hs : s ∈ time := ⟨le_min ht.1 (by positivity), st.trans ht.2⟩
      have good : Prefix r j p s := fun u hu =>
        ih u (Icc_subset_Icc_right hs.2 hu) (hu.2.trans (min_le_right _ _))
      refine next s hs (h.improve hs good) t ht ?_
      rw [abs_of_nonneg (sub_nonneg.mpr st), sub_le_comm]
      rw [Nat.cast_succ, add_mul, one_mul] at le
      exact le_min (sub_le_self t pos.le) (sub_le_iff_le_add.mpr le)
  obtain ⟨m, hm⟩ := exists_nat_gt (1/δ)
  exact fun t ht => stages m t ht (ht.2.trans ((div_lt_iff₀ pos).mp hm).le)

end Orient.Evo.FlowBootstrap
