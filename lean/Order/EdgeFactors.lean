import Orient.Thin.Tensor

/-! Removing attractive image interactions, one ordered pair at a time.
The deletion order for stability can be kept throughout the comparison. -/
noncomputable section
open Finset
open scoped Classical
namespace Orient.Thin.Cluster

variable {ι κ : Type} [DecidableEq ι] {H : Finset ι → ℝ} {g : ι → ι → ℝ}
  {c : ℝ} {t : ι × ι → ℝ} {S : ι → Set κ}

def discount (t : ι × ι → ℝ) (E : Finset (ι × ι)) (H : Finset ι → ℝ) (C : Finset ι) :=
  (∏ e ∈ E, if ({e.1,e.2} : Finset ι) ⊆ C then t e else 1) * H C

def modifyLink (t : ι × ι → ℝ) (E : Finset (ι × ι)) (g : ι → ι → ℝ) (i j : ι) :=
  (∏ e ∈ E, if e = (i,j) ∨ e = (j,i) then t e else 1) * g i j

lemma discount_insert {E : Finset (ι × ι)} {e : ι × ι} (he : e ∉ E)
    (t : ι × ι → ℝ) (H : Finset ι → ℝ) :
    discount t (insert e E) H =
      fun C => if ({e.1,e.2} : Finset ι) ⊆ C then t e * discount t E H C else discount t E H C := by
  funext C
  simp only [discount,prod_insert he,mul_assoc,ite_mul,one_mul]

private lemma edge_split {A C : Finset ι} {a : ι} (ha : a ∈ A) (hd : Disjoint A C)
    (i j : ι) (v : ℝ) :
    (if ({i,j} : Finset ι) ⊆ A ∪ C then v else 1) =
    (if ({i,j} : Finset ι) ⊆ A ∧ a ∈ ({i,j} : Finset ι) then v else 1) *
      (if ({i,j} : Finset ι) ⊆ A.erase a ∪ C then v else 1) *
      ∏ u ∈ C, if (i,j) = (u,a) ∨ (i,j) = (a,u) then v else 1 := by
  have hac := disjoint_left.mp hd ha
  by_cases hi : i = a
  · subst i
    have eq (u : ι) : ((a,j) = (u,a) ∨ (a,j) = (a,u)) ↔ u = j := by simp; grind
    simp only [eq,prod_ite_eq',insert_subset_iff,singleton_subset_iff,mem_union,mem_erase,
      mem_insert,mem_singleton]
    have aux : j ∈ A → j ∉ C := fun h => disjoint_left.mp hd h
    split_ifs <;> simp_all
  by_cases hj : j = a
  · subst j
    have eq (u : ι) : ((i,a) = (u,a) ∨ (i,a) = (a,u)) ↔ u = i := by simp; grind
    simp only [eq,prod_ite_eq',insert_subset_iff,singleton_subset_iff,mem_union,mem_erase,
      mem_insert,mem_singleton]
    have aux : i ∈ A → i ∉ C := fun h => disjoint_left.mp hd h
    split_ifs <;> simp_all
  simp [insert_subset_iff,hi,hj,Ne.symm hi,Ne.symm hj]

theorem discount_stable [Fintype ι] (hs : Stable univ H g c)
    (ht : ∀ e, t e ∈ Set.Icc (0 : ℝ) 1) (E : Finset (ι × ι)) :
    Stable univ (discount t E H) (modifyLink t E g) c := by
  induction E using Finset.induction_on with
  | empty =>
    rw [show discount t ∅ H = H by funext A; simp [discount],
      show modifyLink t ∅ g = g by funext i j; simp [modifyLink]]
    exact hs
  | @insert e E he ih =>
    refine ⟨by simp [discount,hs.empty],hs.nonneg,fun A hA h => ?_⟩
    obtain ⟨a,ha,w,hw,eq⟩ := ih.remove A hA h
    let d := if ({e.1,e.2} : Finset ι) ⊆ A ∧ a ∈ ({e.1,e.2} : Finset ι) then t e else 1
    have hd : d ∈ Set.Icc (0:ℝ) 1 := by unfold d; split; exact ht e; exact ⟨zero_le_one,le_rfl⟩
    refine ⟨a,ha,d*w,?_,fun C hC hdis => ?_⟩
    · rw [abs_mul,abs_of_nonneg hd.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hd.2).trans hw
    have D (U) : discount t (insert e E) H U =
        (if ({e.1,e.2} : Finset ι) ⊆ U then t e else 1) * discount t E H U := by
      rw [discount,prod_insert he,mul_assoc]; rfl
    have G (u) : modifyLink t (insert e E) g u a =
        (if e = (u,a) ∨ e = (a,u) then t e else 1) * modifyLink t E g u a := by
      rw [modifyLink,prod_insert he,mul_assoc]; rfl
    simp only [D,G,prod_mul_distrib,eq C hC hdis]
    rw [edge_split ha hdis]
    unfold d
    simp only [Prod.mk.eta]
    ac_rfl

lemma product_gap {δ : Type} (A : Finset δ) (f : δ → ℝ)
    (h : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    1 - ∏ i ∈ A, f i ≤ ∑ i ∈ A, (1-f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have u := prod_le_one₀ (s := A) (fun i _ => (h i).1) (fun i _ => (h i).2)
    nlinarith [(h i).2]

theorem discount_link {K d : ℝ} {i j : ι} (hl : Link (S i) (S j) (g i j) K)
    (ht : ∀ e, t e ∈ Set.Icc (0:ℝ) 1) (hd : 0 ≤ d)
    (hx : 1-t (i,j) ≤ d) (hy : 1-t (j,i) ≤ d) (E : Finset (ι × ι)) :
    Link (S i) (S j) (modifyLink t E g i j) (K+2*d) := by
  let U := E.filter fun e => e = (i,j) ∨ e = (j,i)
  have eq : modifyLink t E g i j = (∏ e ∈ U, t e) * g i j := by
    rw [modifyLink,← prod_filter]
  have hu : U ⊆ {(i,j),(j,i)} := by intro e h; simpa using (mem_filter.mp h).2
  have hU : (U.card:ℝ) ≤ 2 := by
    exact_mod_cast (card_le_card hu).trans (card_le_two)
  have gap : 1-(∏ e ∈ U, t e) ≤ 2*d := by
    refine (product_gap U t ht).trans ((sum_le_card_nsmul _ _ d ?_).trans ?_)
    · intro e he
      rcases (mem_filter.mp he).2 with rfl|rfl
      · exact hx
      · exact hy
    rw [nsmul_eq_mul]; gcongr
  have a := prod_nonneg (s := U) fun e _ => (ht e).1
  have b := prod_le_one₀ (s := U) (fun e _ => (ht e).1) (fun e _ => (ht e).2)
  rw [eq]
  constructor
  · rw [show (∏ e ∈ U, t e)*g i j-1 = (∏ e ∈ U, t e)*(g i j-1)+((∏ e ∈ U, t e)-1) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg a]
      exact (mul_le_of_le_one_left (abs_nonneg _) b).trans hl.1
    rw [abs_of_nonpos (sub_nonpos.mpr b),neg_sub]; exact gap
  intro h
  rw [abs_mul,abs_of_nonneg a]
  exact (add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) b) _).trans
    ((hl.2 h).trans (le_add_of_nonneg_right (by positivity)))

end Orient.Thin.Cluster
