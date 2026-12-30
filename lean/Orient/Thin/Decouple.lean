import Orient.Thin.Convolution

/-! Resample the marks read by one pin. The functions on the other
particles are allowed to depend on the same marks. In the expansion
every new pin pays one pair difference, or a local overlap. -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Orient.Thin.Cluster

variable {ι κ α : Type*} [DecidableEq ι] [Fintype κ] [Fintype α] [Nonempty α]
  {A B D : Finset ι} {a : ι} {S : ι → Set κ}
  {F : ι → (κ → α) → ℝ} {h : (κ → α) → ℝ} {b : ℝ}

def Reads (s : Set κ) (h : (κ → α) → ℝ) :=
  ∀ t u, Set.EqOn t u s → h t = h u

def marks (S : ι → Set κ) (A : Finset ι) := {j | ∃ i ∈ A, j ∈ S i}

def splice (s : Set κ) (t u : κ → α) (j : κ) := if j ∈ s then t j else u j

lemma average_splice (s : Set κ) (h : (κ → α) → ℝ) :
    (𝔼 t, 𝔼 u, h (splice s t u)) = 𝔼 t, h t := by
  let e : ((κ → α) × (κ → α)) ≃ ((κ → α) × (κ → α)) :=
    Equiv.mk (fun p => (splice s p.1 p.2,splice s p.2 p.1))
      (fun p => (splice s p.1 p.2,splice s p.2 p.1))
      (by rintro ⟨t,u⟩; ext j <;> by_cases hj : j ∈ s <;> simp [splice,hj])
      (by rintro ⟨t,u⟩; ext j <;> by_cases hj : j ∈ s <;> simp [splice,hj])
  have he := Fintype.expect_equiv e (fun p => h (splice s p.1 p.2)) (fun p => h p.1)
    (fun _ => rfl)
  simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,
    sum_const,card_univ,nsmul_eq_mul,← mul_sum] at he
  simp only [Fintype.expect_eq_sum_div_card,← sum_div,div_div]
  rw [he,mul_div_mul_left _ _ (by positivity)]

def expose (S : ι → Set κ) (g : ι → ι → ℝ) (F : ι → (κ → α) → ℝ)
    (a : ι) (h : (κ → α) → ℝ) (t : κ → α) (D : Finset ι) (u : κ → α) :=
  h (splice (S a) t u) * ∏ i ∈ D, (g i a * F i (splice (S a) t u) - F i u)

omit [Fintype κ] [Fintype α] [Nonempty α] in
lemma expose_reads (g : ι → ι → ℝ) (hF : ∀ i, Reads (S i) (F i))
    (hh : Reads (marks S A) h) (a : ι) (t : κ → α) (D : Finset ι) :
    Reads (marks S (A.erase a ∪ D)) (expose S g F a h t D) := by
  intro u v he
  have ht (j : κ) (hj : j ∈ marks S A) : splice (S a) t u j = splice (S a) t v j := by
    unfold splice
    split
    · rfl
    next hn =>
      obtain ⟨i,hi,hj⟩ := hj
      have hne : i ≠ a := by rintro rfl; contradiction
      exact he ⟨i,mem_union_left _ (mem_erase.mpr ⟨hne,hi⟩),hj⟩
  refine congrArg₂ (· * ·) (hh _ _ (fun j hj => ht j hj)) (prod_congr rfl fun i hi => ?_)
  have h1 : Set.EqOn u v (S i) := fun _ hj => he ⟨i,mem_union_right _ hi,hj⟩
  have h2 : Set.EqOn (splice (S a) t u) (splice (S a) t v) (S i) := by
    intro j hj
    unfold splice
    split
    · rfl
    exact h1 hj
  rw [hF _ _ _ h2,hF _ _ _ h1]

def Link (s t : Set κ) (g K : ℝ) :=
  |g-1| ≤ K ∧ (¬Disjoint s t → |g|+1 ≤ K)

omit [Fintype κ] [Fintype α] [Nonempty α] [DecidableEq ι] in
lemma expose_bound {g K : ι → ι → ℝ} (hF : ∀ i, Reads (S i) (F i))
    (hf : ∀ i u, |F i u| ≤ 1) (hh : ∀ u, |h u| ≤ b) (t : κ → α)
    (he : ∀ i ∈ D, Link (S i) (S a) (g i a) (K i a)) (u : κ → α) :
    |expose S g F a h t D u| ≤ b * ∏ i ∈ D, K i a := by
  rw [expose,abs_mul,Finset.abs_prod]
  refine mul_le_mul (hh _) (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => ?_)
    (prod_nonneg fun _ _ => abs_nonneg _) ((abs_nonneg _).trans (hh u))
  by_cases hd : Disjoint (S i) (S a)
  · have e : F i (splice (S a) t u) = F i u := hF i _ _ fun _ hj =>
      ite_eq_right (Set.disjoint_left.mp hd hj)
    rw [e,← sub_one_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf i u)).trans (he i hi).1
  refine (abs_sub _ _).trans ((add_le_add ?_ (hf i u)).trans ((he i hi).2 hd))
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hf i _)

def pinned (H : Finset ι → ℝ) (F : ι → (κ → α) → ℝ)
    (A : Finset ι) (h : (κ → α) → ℝ) (C : Finset ι) :=
  H (A ∪ C) * 𝔼 u, h u * ∏ i ∈ C, F i u

def moment (H : Finset ι → ℝ) (F : ι → (κ → α) → ℝ) :=
  pinned H F ∅ (fun _ => 1)

omit [Nonempty α] in
lemma moment_apply (H : Finset ι → ℝ) (F : ι → (κ → α) → ℝ) (C : Finset ι) :
    moment H F C = H C * 𝔼 t, ∏ i ∈ C, F i t := by simp [moment,pinned]

lemma pinned_expand {H : Finset ι → ℝ} {g : ι → ι → ℝ} {w : ℝ} {C : Finset ι}
    (S : ι → Set κ) (F : ι → (κ → α) → ℝ) (h : (κ → α) → ℝ)
    (hw : H (A ∪ C) = w * H (A.erase a ∪ C) * ∏ i ∈ C, g i a) :
    pinned H F A h C = w * 𝔼 t, ∑ D ∈ C.powerset,
      pinned H F (A.erase a ∪ D) (expose S g F a h t D) (C \ D) := by
  rw [pinned,hw,← average_splice (S a),mul_assoc,mul_assoc]
  congr 1
  rw [mul_expect,mul_expect]
  refine expect_congr rfl fun t _ => ?_
  rw [mul_expect,mul_expect]
  have e (u : κ → α) : (∏ i ∈ C, g i a) * (h (splice (S a) t u) *
      ∏ i ∈ C, F i (splice (S a) t u)) =
      ∑ D ∈ C.powerset, expose S g F a h t D u * ∏ i ∈ C \ D, F i u := by
    rw [mul_left_comm,← prod_mul_distrib]
    have h1 := prod_add (fun i => g i a * F i (splice (S a) t u) - F i u) (fun i => F i u) C
    simp only [sub_add_cancel] at h1
    rw [h1,mul_sum]
    simp only [expose,mul_assoc]
  simp_rw [e,mul_sum]
  rw [expect_sum_comm]
  refine sum_congr rfl fun D hd => ?_
  rw [pinned,union_assoc,union_sdiff_of_subset (mem_powerset.mp hd),mul_expect]

def connected (H : Finset ι → ℝ) (F : ι → (κ → α) → ℝ) (A : Finset ι)
    (h : (κ → α) → ℝ) := quotient (pinned H F A h) (moment H F)

theorem connected_step {H : Finset ι → ℝ} {g : ι → ι → ℝ} {w : ℝ}
    (S : ι → Set κ) (F : ι → (κ → α) → ℝ) (h : (κ → α) → ℝ)
    (hw : ∀ C ⊆ B, H (A ∪ C) = w * H (A.erase a ∪ C) * ∏ i ∈ C, g i a) :
    connected H F A h B = w * 𝔼 t, ∑ D ∈ B.powerset,
      connected H F (A.erase a ∪ D) (expose S g F a h t D) (B \ D) := by
  unfold connected quotient conv
  rw [mul_expect]
  conv_rhs => simp only [mul_sum]
  rw [expect_sum_comm]
  simp_rw [expect_sum_comm]
  symm
  refine Eq.trans (b := ∑ C ∈ B.powerset, ∑ D ∈ C.powerset, 𝔼 t,
    w * (pinned H F (A.erase a ∪ D) (expose S g F a h t D) (C \ D) *
      invSeq (moment H F) (B \ C))) ?_ ?_
  · rw [split_sum]
    refine sum_congr rfl fun D _ => sum_congr rfl fun E he => ?_
    have e : (D ∪ E) \ D = E :=
      union_sdiff_cancel_left (disjoint_sdiff_self_right.mono_right (mem_powerset.mp he))
    rw [e,sdiff_sdiff_left]; rfl
  refine sum_congr rfl fun C hc => ?_
  rw [pinned_expand S F h (hw C (mem_powerset.mp hc)),← expect_sum_comm,mul_expect,expect_mul]
  exact expect_congr rfl fun t _ => by rw [mul_assoc,sum_mul,mul_sum]

end Orient.Thin.Cluster
