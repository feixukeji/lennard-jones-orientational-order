import SunHu.Scales

/-! §5.1. Nets and delayed registrations in an arbitrary metric,
including the quotient metric of a period. -/
open Finset
open scoped Classical
noncomputable section
namespace SunHu.Nets
variable {α : Type*} [MetricSpace α]

def Covers (P N : Finset α) (r : ℝ) := ∀ x ∈ P, ∃ y ∈ N, dist x y ≤ r
def Sparse (N : Finset α) (r : ℝ) := ∀ x ∈ N, ∀ y ∈ N, x ≠ y → r < dist x y
def near (N : Finset α) (r : ℝ) (x : α) := N.filter (fun y => dist x y ≤ r)
def isolated (N : Finset α) (r : ℝ) := N.filter fun y =>
  ∀ z ∈ N, y ≠ z → r < dist y z

theorem disjoint_cells {T : Finset α} {r : ℝ} (sep : Sparse T (2*r))
    (N : Finset α) : (T:Set α).PairwiseDisjoint (near N r) := by
  intro x hx y hy ne
  apply disjoint_left.mpr
  intro z a b
  have u := (mem_filter.mp a).2
  have v := (mem_filter.mp b).2
  linarith [dist_triangle_right x y z,sep x hx y hy ne]

theorem count_cells {T : Finset α} {r : ℝ} (sep : Sparse T (2*r))
    (N : Finset α) : ∑ x ∈ T, (near N r x).card ≤ N.card := by
  rw [←card_biUnion (disjoint_cells sep N)]
  apply card_le_card
  intro y h
  obtain ⟨x,_,u⟩ := mem_biUnion.mp h
  exact (mem_filter.mp u).1

theorem double {N : Finset α} {r a : ℝ} (ha : 0 ≤ a) {x : α}
    (h : ∃ y ∈ N, dist x y ≤ r) :
    2 ≤ (near N (r+a) x).card + (near (isolated N a) (r+a) x).card := by
  obtain ⟨y,hy,hxy⟩ := h
  have m : y ∈ near N (r+a) x := mem_filter.mpr ⟨hy,by linarith⟩
  by_cases p : ∀ z ∈ N, y ≠ z → a < dist y z
  · have n : y ∈ near (isolated N a) (r+a) x :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨hy,p⟩,by linarith⟩
    have := card_pos.mpr ⟨_,m⟩
    have := card_pos.mpr ⟨_,n⟩
    omega
  · push Not at p
    obtain ⟨z,hz,ne,d⟩ := p
    have n : z ∈ near N (r+a) x :=
      mem_filter.mpr ⟨hz,(dist_triangle x y z).trans (add_le_add hxy d)⟩
    have := one_lt_card.mpr ⟨_,m,_,n,ne⟩
    omega

theorem recurrence {P Q N T : Finset α} {r a : ℝ} (ha : 0 ≤ a)
    (cover : Covers P N r) (inside : T ⊆ Q) (sep : Sparse T (2*(r+a))) :
    2*T.card ≤ 2*(Q \ P).card + N.card + (isolated N a).card := by
  have m : Sparse (T ∩ P) (2*(r+a)) :=
    fun x hx y hy => sep x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
  have h := sum_le_sum (s:=T ∩ P)
    (fun x hx => double ha (cover x (mem_inter.mp hx).2))
  rw [sum_add_distrib,sum_const,smul_eq_mul] at h
  have k := h.trans (add_le_add (count_cells m N) (count_cells m (isolated N a)))
  have sub : T \ P ⊆ Q \ P := fun x hx => mem_sdiff.mpr
    ⟨inside (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have := card_le_card sub
  have := card_inter_add_card_sdiff T P
  omega

theorem final_net {P Q N T : Finset α} {r : ℝ}
    (cover : Covers P N r) (inside : T ⊆ Q) (sep : Sparse T (2*r)) :
    T.card ≤ N.card + (Q \ P).card := by
  have m : Sparse (T ∩ P) (2*r) :=
    fun x hx y hy => sep x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
  have h (x) (hx : x ∈ T ∩ P) : 1 ≤ (near N r x).card := by
    obtain ⟨y,e,le⟩ := cover x (mem_inter.mp hx).2
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨e,le⟩⟩
  have k := (sum_le_sum h).trans (count_cells m N)
  simp only [sum_const,smul_eq_mul,mul_one] at k
  have sub : T \ P ⊆ Q \ P := fun x hx => mem_sdiff.mpr
    ⟨inside (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have := card_le_card sub
  have := card_inter_add_card_sdiff T P
  omega




/-- An extra terminal nⱼ can be kept. No earlier scale is used at j=0. -/
theorem prefix_bound (n p I : ℕ → ℕ) (init : n 0 ≤ p 0) (j : ℕ)
    (step : ∀ i < j, 2*n (i+1) + 2*p i ≤ 2*p (i+1) + n i + I i) :
    (∑ i ∈ range (j+1), n i) + n j ≤ 2*p j + ∑ i ∈ range j, I i := by
  induction j with
  | zero => simp; omega
  | succ j ih =>
    specialize ih (fun i hi => step i (by omega))
    rw [sum_range_succ,sum_range_succ I]
    specialize step j (by omega)
    omega

def delay (p : ℕ → ℕ) (j : ℕ) := ∑ i ∈ range j, (i+1)*(p (i+1) - p i)

theorem delay_id {p : ℕ → ℕ} (m : Monotone p) (j : ℕ) :
    (∑ i ∈ range (j+1), p i) + delay p j = (j+1)*p j := by
  unfold delay
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,sum_range_succ (fun i => (i+1)*(p (i+1) - p i)) j]
    have e : (j+1)*(p (j+1)-p j) + (j+1)*p j = (j+1)*p (j+1) := by
      rw [←mul_add,Nat.sub_add_cancel (m (Nat.le_succ j))]
    rw [Nat.succ_mul (j+1) (p (j+1))]
    omega

theorem total {P N : ℕ → Finset α} {r a : ℕ → ℝ} (j : ℕ)
    (m : Monotone P) (inP : ∀ i ≤ j, N i ⊆ P i)
    (cover : ∀ i < j, Covers (P i) (N i) (r i))
    (ha : ∀ i < j, 0 ≤ a i)
    (sep : ∀ i < j, Sparse (N (i+1)) (2*(r i+a i)))
    (sep' : ∀ i < j, Sparse (N j) (2*r i))
    (failure : (N j).Nonempty) :
    (∑ i ∈ range (j+1), (N i).card) ≤
        2*(P j).card + ∑ i ∈ range j, (isolated (N i) (a i)).card ∧
    j+1 ≤ 2*(P j).card + (∑ i ∈ range j, (isolated (N i) (a i)).card)
          + delay (fun i => (P i).card) j := by
  let p := fun i => (P i).card
  let n := fun i => (N i).card
  let I := fun i => (isolated (N i) (a i)).card
  have pm : Monotone p := fun _ _ e => card_le_card (m e)
  have y := prefix_bound n p I (card_le_card (inP 0 (by omega))) j (by
    intro i hi
    have b := recurrence (ha _ hi) (cover _ hi) (inP (i+1) hi) (sep _ hi)
    rw [card_sdiff_of_subset (m (show i ≤ i+1 by omega))] at b
    unfold n p I
    have := card_le_card (m (show i ≤ i+1 by omega))
    omega)
  have t (i) (hi : i ∈ range (j+1)) : n j + p i ≤ n i + p j := by
    rcases (Nat.le_of_lt_succ (mem_range.mp hi)).eq_or_lt with e|e
    · rw [e]
    have b := final_net (cover i e) (inP j le_rfl) (sep' i e)
    rw [card_sdiff_of_subset (m e.le)] at b
    unfold n p
    have := card_le_card (m e.le)
    omega
  have h := sum_le_sum t
  simp only [sum_add_distrib,sum_const,card_range,smul_eq_mul] at h
  have k : j+1 ≤ (j+1)*n j := Nat.le_mul_of_pos_right _ (card_pos.mpr failure)
  have a' := delay_id pm j
  change (∑ i ∈ range (j+1), n i) ≤ 2*p j + ∑ i ∈ range j, I i ∧
    j+1 ≤ 2*p j + (∑ i ∈ range j, I i) + delay p j
  constructor <;> omega

end SunHu.Nets

