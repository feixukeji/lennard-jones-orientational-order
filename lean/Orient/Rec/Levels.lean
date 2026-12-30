import Orient.Rec.Active

/-! Multiplicities of the dyadic levels in §5.1, including both ends. -/
noncomputable section
open scoped Classical
namespace Orient.Rec

private lemma span_card (T : Finset ℕ) (b : ℕ) (h : ∀ i ∈ T, ∀ k ∈ T,
    2^k ≤ 2^i*b) : T.card ≤ Nat.clog 2 b + 1 := by
  rcases T.eq_empty_or_nonempty with rfl|e
  · simp
  let i := T.min' e
  have ss : T ⊆ Finset.Icc i (i + Nat.clog 2 b) := by
    intro k hk
    refine Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hk,?_⟩
    apply (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
    rw [pow_add]
    exact (h i (T.min'_mem e) k hk).trans
      (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) b))
  exact (Finset.card_le_card ss).trans (by rw [Nat.card_Icc]; omega)

def levels (M : ℕ) := Finset.range (Nat.clog 2 M + 1)
def fineLevels (M u : ℕ) := (levels M).filter fun l => M < 2^l * u
def block (M u b : ℕ) := (levels M).filter fun l => 2^l*u ≤ M ∧ M < 2^l*u*b

lemma fine_card {M : ℕ} (hm : 1 < M) (u : ℕ) :
    (fineLevels M u).card ≤ Nat.clog 2 (2*u)+1 := by
  apply span_card
  intro i hi k hk
  have lo := (Finset.mem_filter.mp hi).2
  have lt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
  have e : k ≤ (Nat.clog 2 M).pred+1 := by rw [Nat.pred_eq_sub_one]; omega
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) e).trans ?_
  rw [pow_succ,show 2^i*(2*u) = 2^i*u*2 by ring]
  exact Nat.mul_le_mul_right _ ((Nat.pow_pred_clog_lt_self (by decide) hm).le.trans lo.le)

lemma block_card (M u b : ℕ) : (block M u b).card ≤ Nat.clog 2 b + 1 := by
  apply span_card
  intro i hi k hk
  have e := (Finset.mem_filter.mp hk).2.1.trans_lt (Finset.mem_filter.mp hi).2.2
  rw [mul_right_comm (2^i) u b] at e
  by_contra! ne
  exact e.not_ge (Nat.mul_le_mul_right _ ne.le)

lemma level_cover (a : Params) (j : ℕ) (hm : 1 < a.M j) (hb : 101 ≤ a.B)
    (l : ℕ) (hl : l ∈ levels (a.M j)) :
    l ∈ fineLevels (a.M j) (a.R 0) ∨
      ∃ i ∈ Finset.range (j+1), l ∈ block (a.M j) (a.R i) a.B := by
  by_cases e : a.M j < 2^l * a.R 0
  · exact .inl (Finset.mem_filter.mpr ⟨hl,e⟩)
  let S := (Finset.range (j+1)).filter fun i => 2^l * a.R i ≤ a.M j
  have m : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),le_of_not_gt e⟩⟩
  let i := S.max' m
  obtain ⟨hi,lo⟩ := Finset.mem_filter.mp (S.max'_mem m)
  refine .inr ⟨i,hi,Finset.mem_filter.mpr ⟨hl,lo,?_⟩⟩
  have ij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rcases ij.eq_or_lt with t|t
  · rw [t,Params.M]
    have g : 0 < a.R j := by unfold Params.M at hm; omega
    have h := Nat.mul_lt_mul_of_pos_right (show 100 < a.B by omega) g
    rw [mul_comm a.B] at h
    exact h.trans_le (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity)))
  by_contra! g
  have q : i+1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
    rw [show a.R (i+1) = a.R i * a.B by simp [Params.R,pow_succ,mul_assoc],← mul_assoc]
    exact g
  exact (Nat.lt_succ_self i).not_ge (Finset.le_max' _ _ q)

lemma sum_levels {a : Params} {j : ℕ} (hm : 1 < a.M j) (hb : 101 ≤ a.B)
    (f g : ℕ → ℝ) (k : ℝ) (hk : 0 ≤ k) (hg : ∀ i, 0 ≤ g i)
    (h₁ : ∀ l, f l ≤ k) (h₂ : ∀ i l, 2^l*a.R i ≤ a.M j → f l ≤ g i) :
    ∑ l ∈ levels (a.M j), f l ≤ (Nat.clog 2 (2*a.R 0)+1:ℝ)*k +
      (Nat.clog 2 a.B+1:ℝ)*∑ i ∈ Finset.range (j+1), g i := by
  let F := fineLevels (a.M j) (a.R 0)
  let T i := block (a.M j) (a.R i) a.B
  let I := Finset.range (j+1)
  have h (l) (hl : l ∈ levels (a.M j)) :
      f l ≤ (if l ∈ F then k else 0) + ∑ i ∈ I, if l ∈ T i then g i else 0 := by
    have nn (i) (_ : i ∈ I) : 0 ≤ if l ∈ T i then g i else 0 := by
      split <;> first | exact hg _ | exact le_rfl
    rcases level_cover a j hm hb l hl with t|⟨i,hi,t⟩
    · rw [ite_eq_left (show l ∈ F from t)]
      exact (h₁ l).trans (le_add_of_nonneg_right (Finset.sum_nonneg nn))
    refine le_add_of_nonneg_of_le (by split <;> first | exact hk | exact le_rfl) ?_
    refine le_trans ?_ (Finset.single_le_sum nn hi)
    rw [ite_eq_left (show l ∈ T i from t)]
    exact h₂ i l (Finset.mem_filter.mp t).2.1
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := levels (a.M j)) (t := I),Finset.mul_sum]
  apply add_le_add
  · rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hk
    exact_mod_cast (Finset.card_le_card (show ((levels (a.M j)).filter (· ∈ F)) ⊆ F
      from fun _ t => (Finset.mem_filter.mp t).2)).trans (fine_card hm _)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hg i)
  exact_mod_cast (Finset.card_le_card (show ((levels (a.M j)).filter (· ∈ T i)) ⊆ T i
    from fun _ t => (Finset.mem_filter.mp t).2)).trans (block_card _ _ _)

end Orient.Rec
