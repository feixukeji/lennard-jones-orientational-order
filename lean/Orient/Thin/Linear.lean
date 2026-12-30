import Orient.Thin.SeriesBound

/-! Separate linearity of the rooted coefficient at a label. We use
divided differences, including the convention for a zero divisor. -/
noncomputable section
open Finset LJ
open scoped Classical BigOperators
namespace Orient.Thin.Cluster
variable {ι κ α : Type*} [DecidableEq ι] {i a : ι} {T D : Finset ι}
  {f g u : Finset ι → ℝ} {t : ℝ}

def ChangeAt (i : ι) (t : ℝ) (f g u : Finset ι → ℝ) (T : Finset ι) :=
  if i ∈ T then u T = (f T - g T) / t else f T = g T ∧ u T = f T

def Change (i : ι) (t : ℝ) (f g u : Finset ι → ℝ) := ∀ T, ChangeAt i t f g u T

lemma ChangeAt.prod {f' g' u' : Finset ι → ℝ} (h : ChangeAt i t f g u T)
    (h' : ChangeAt i t f' g' u' D)
    (hd : Disjoint T D) :
    if i ∈ T ∪ D then u T * u' D = (f T * f' D - g T * g' D) / t
    else f T * f' D = g T * g' D ∧ u T * u' D = f T * f' D := by
  unfold ChangeAt at h h'
  by_cases hl : i ∈ T
  · have hr := disjoint_left.mp hd hl
    simp only [hl,hr,mem_union,true_or,ite_true,ite_false] at *
    rw [h,h'.2,h'.1,← sub_mul,div_mul_eq_mul_div]
  simp only [hl,mem_union,false_or,ite_false] at *
  by_cases hr : i ∈ D
  · rw [ite_eq_left hr] at h' ⊢
    rw [h',h.2,h.1,← mul_sub,mul_div_assoc]
  rw [ite_eq_right hr] at h' ⊢
  rw [h.2,h'.2,h.1,h'.1]
  exact ⟨rfl,rfl⟩

lemma Change.inverse (h : Change i t f g u) : Change i t (invSeq f) (invSeq g) (invSeq u) := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    have he (D) (hd : D ∈ T.powerset.erase T) :
        if i ∈ T then invSeq u D * u (T \ D) =
          (invSeq f D * f (T \ D) - invSeq g D * g (T \ D)) / t
        else invSeq f D * f (T \ D) = invSeq g D * g (T \ D) ∧
          invSeq u D * u (T \ D) = invSeq f D * f (T \ D) := by
      obtain ⟨hn,hd⟩ := mem_erase.mp hd
      have hs := mem_powerset.mp hd
      have h1 := ih D (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hn⟩)
      have h2 := h1.prod (h (T \ D)) disjoint_sdiff_self_right
      rwa [union_sdiff_of_subset hs] at h2
    simp only [ChangeAt,invSeq_eq (B := T)]
    by_cases hi : i ∈ T
    · simp only [hi,ite_true] at he ⊢
      have hz : unitSeq T = 0 := ite_eq_right (ne_empty_of_mem hi)
      rw [sum_congr rfl he,← sum_div,sum_sub_distrib,hz]; ring
    simp only [hi,ite_false] at he ⊢
    exact ⟨congrArg _ (sum_congr rfl fun D hd => (he D hd).1),
      congrArg _ (sum_congr rfl fun D hd => (he D hd).2)⟩

lemma Change.root (h : Change i t f g u) (hi : i ∈ T) (ha : a ∈ T) :
    rooted u a (T.erase a) = (rooted f a (T.erase a) - rooted g a (T.erase a)) / t := by
  simp only [rooted,quotient,conv,← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun D hd => ?_
  have hd' := mem_powerset.mp hd
  have hdis : Disjoint (insert a D) (T.erase a \ D) := by
    rw [disjoint_insert_left]
    exact ⟨by simp,disjoint_sdiff_self_right⟩
  have he := (h (insert a D)).prod (h.inverse _) hdis
  rwa [insert_union,union_sdiff_of_subset hd',insert_erase ha,ite_eq_left hi] at he

variable [Fintype κ] [Fintype α] {F G U : ι → (κ → α) → ℝ}

lemma change_moment (H : Finset ι → ℝ)
    (he : ∀ j, j ≠ i → F j = G j ∧ U j = F j)
    (hi : ∀ v, U i v = (F i v - G i v) / t) :
    Change i t (moment H F) (moment H G) (moment H U) := by
  intro T
  simp only [ChangeAt,moment_apply]
  have eq (S : Finset ι) (hs : i ∉ S) (v) :
      (∏ j ∈ S, F j v) = ∏ j ∈ S, G j v :=
    prod_congr rfl fun j hj => congrFun (he j (by rintro rfl; contradiction)).1 v
  have eq' (S : Finset ι) (hs : i ∉ S) (v) :
      (∏ j ∈ S, U j v) = ∏ j ∈ S, F j v :=
    prod_congr rfl fun j hj => congrFun (he j (by rintro rfl; contradiction)).2 v
  by_cases hm : i ∈ T
  · rw [ite_eq_left hm,← mul_sub,mul_div_assoc]
    refine congrArg _ ?_
    simp only [Fintype.expect_eq_sum_div_card,← sub_div,← sum_sub_distrib]
    rw [div_right_comm _ _ t]
    refine congrArg (· / (Fintype.card (κ → α) : ℝ)) ?_
    rw [sum_div]
    refine sum_congr rfl fun v _ => ?_
    simp only [← mul_prod_erase T _ hm,eq' _ (notMem_erase i T),eq _ (notMem_erase i T),hi,
      ← sub_mul,div_mul_eq_mul_div]
  rw [ite_eq_right hm]
  simp only [eq' T hm,eq T hm,and_self]

end Orient.Thin.Cluster
