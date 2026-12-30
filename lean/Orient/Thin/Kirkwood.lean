import Orient.Thin.Forest
import Orient.Thin.Decouple

/-! A finite Kirkwood–Salsburg estimate with local shared marks. The
deletion order can depend on the pinned configuration. -/
noncomputable section
open Finset
open scoped Classical
namespace Orient.Thin.Cluster

variable {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype α] [Nonempty α]
  {A B T : Finset ι} {S : ι → Set κ} {F : ι → (κ → α) → ℝ}
  {h : (κ → α) → ℝ} {b c : ℝ} {H : Finset ι → ℝ} {K g : ι → ι → ℝ}

structure Stable (T : Finset ι) (H : Finset ι → ℝ) (g : ι → ι → ℝ) (c : ℝ) : Prop where
  empty : H ∅ = 1
  nonneg : 0 ≤ c
  remove : ∀ A ⊆ T, A.Nonempty → ∃ a ∈ A, ∃ w : ℝ, |w| ≤ c ∧
    ∀ C ⊆ T, Disjoint A C → H (A ∪ C) = w * H (A.erase a ∪ C) * ∏ i ∈ C, g i a

omit [Fintype ι] in
lemma connected_empty (hH : H ∅ = 1) (F : ι → (κ → α) → ℝ)
    (hh : Reads (marks S ∅) h) (B : Finset ι) :
    connected H F ∅ h B = h (Classical.arbitrary _) * unitSeq B := by
  have h1 : moment H F ∅ = 1 := by simp [moment_apply,hH]
  have e (C : Finset ι) : pinned H F ∅ h C = h (Classical.arbitrary _) * moment H F C := by
    have he (t) : h t = h (Classical.arbitrary _) := hh t _ (by simp [marks,Set.EqOn])
    simp only [pinned,moment_apply,empty_union,he,← mul_expect]
    ring
  rw [connected,quotient,← conv_inv h1,conv,conv]
  simp only [e,mul_sum,mul_assoc]

theorem connected_bound (hs : Stable T H g c) (hK : ∀ i j, 0 ≤ K i j)
    (hl : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Link (S i) (S j) (g i j) (K i j))
    (hF : ∀ i, Reads (S i) (F i)) (hf : ∀ i u, |F i u| ≤ 1)
    (hab : Disjoint A B) (ht : A ∪ B ⊆ T)
    (hh : Reads (marks S A) h) (hb : ∀ u, |h u| ≤ b) :
    |connected H F A h B| ≤ b * c^(A.card+B.card) * forestSum K A B := by
  suffices main : ∀ n : ℕ, ∀ (A B : Finset ι), A.card+B.card = n → Disjoint A B → A ∪ B ⊆ T →
      ∀ (h : (κ → α) → ℝ) (b : ℝ), Reads (marks S A) h → (∀ u, |h u| ≤ b) →
      |connected H F A h B| ≤ b * c^n * forestSum K A B from
    main _ A B rfl hab ht h b hh hb
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A B hn hab ht h b hh hb
    rcases A.eq_empty_or_nonempty with rfl|ha
    · rw [connected_empty hs.empty F hh,forest_no_root]
      rcases B.eq_empty_or_nonempty with rfl|hB
      · subst n
        simpa [unitSeq] using hb (Classical.arbitrary _)
      simp [unitSeq,hB.ne_empty]
    have hc := hs.nonneg
    have hb' := (abs_nonneg _).trans (hb (Classical.arbitrary _))
    obtain ⟨hA,hB⟩ := union_subset_iff.mp ht
    obtain ⟨a,ha,w,hw,he⟩ := hs.remove A hA ha
    have ha' : a ∉ B := disjoint_left.mp hab ha
    have hstep (C : Finset ι) (hC : C ⊆ B) := he C (hC.trans hB) (hab.mono_right hC)
    rw [connected_step S F h hstep,abs_mul]
    have hn' : n-1+1 = n := by have := card_pos.mpr ‹A.Nonempty›; omega
    let price := fun D : Finset ι => ∏ i ∈ D, K i a
    let R := fun D : Finset ι => price D * forestSum K (A.erase a ∪ D) (B \ D)
    refine le_trans (b := c * (b * c^(n-1) * ∑ D ∈ B.powerset, R D))
      (mul_le_mul hw ((abs_expect_le _ _).trans ?_) (abs_nonneg _) hc) ?_
    · refine expect_le univ_nonempty fun t _ => ?_
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun D hd => ?_)
      have hD := mem_powerset.mp hd
      have hD' : Disjoint (A.erase a) D := hab.mono (erase_subset _ _) hD
      have heq : (A.erase a ∪ D).card + (B \ D).card = n-1 := by
        rw [card_union_of_disjoint hD',card_erase_of_mem ha,card_sdiff_of_subset hD]
        have := card_le_card hD
        have := card_pos.mpr ‹A.Nonempty›
        omega
      have hdis : Disjoint (A.erase a ∪ D) (B \ D) :=
        disjoint_union_left.mpr ⟨hab.mono (erase_subset _ _) sdiff_subset,disjoint_sdiff_self_right⟩
      have hsub : (A.erase a ∪ D) ∪ (B \ D) ⊆ T :=
        union_subset (union_subset ((erase_subset _ _).trans hA) (hD.trans hB))
          (sdiff_subset.trans hB)
      have hlink : ∀ i ∈ D, Link (S i) (S a) (g i a) (K i a) := fun i hi =>
        hl _ (hB (hD hi)) _ (hA ha) (by rintro rfl; exact ha' (hD hi))
      refine (ih (n-1) (by omega) _ _ heq hdis hsub _ _
        (expose_reads g hF hh a t D) (expose_bound hF hf hb t hlink)).trans ?_
      unfold R price
      exact le_of_eq (by ring)
    · rw [← mul_assoc,show c * (b * c^(n-1)) = b*c^n by
        rw [mul_left_comm,← pow_succ',hn']]
      exact mul_le_mul_of_nonneg_left (forest_step hK ha hab) (by positivity)

theorem rooted_bound (hs : Stable T H g c) (hK : ∀ i j, 0 ≤ K i j)
    (hl : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Link (S i) (S j) (g i j) (K i j))
    (hF : ∀ i, Reads (S i) (F i)) (hf : ∀ i u, |F i u| ≤ 1) {a : ι}
    (ha : a ∈ T) :
    |rooted (moment H F) a (T.erase a)| ≤ c^T.card * forestSum K {a} (T.erase a) := by
  have hh : Reads (marks S {a}) (F a) :=
    fun t u he => hF _ _ _ fun j hj => he ⟨a,mem_singleton_self _,hj⟩
  have ht : {a} ∪ T.erase a = T := by rw [singleton_union,insert_erase ha]
  have h1 := connected_bound hs hK hl hF hf (B := T.erase a) (by simp)
    (le_of_eq ht) hh (hf a)
  have e : connected H F {a} (F a) (T.erase a) = rooted (moment H F) a (T.erase a) := by
    refine sum_congr rfl fun C hc => congrArg (· * _) ?_
    have hn : a ∉ C := fun h => notMem_erase _ _ (mem_powerset.mp hc h)
    simp only [moment_apply,pinned,singleton_union,prod_insert hn]
  rw [e,card_singleton,add_comm 1,card_erase_add_one ha,one_mul] at h1
  exact h1

end Orient.Thin.Cluster
