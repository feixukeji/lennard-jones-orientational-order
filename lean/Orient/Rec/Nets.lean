import Orient.Rec.Packing

/-! §5.1. The nets need not be nested. At consecutive scales each old
representative claims a disjoint neighbourhood in the previous net. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec

structure Net (p : Period) (d : ℝ) (P N : Finset Plane) : Prop where
  sub : N ⊆ P
  apart : Apart p d N id
  cover : ∀ x ∈ P, ∃ y ∈ N, sepDist p x y ≤ d

variable {p : Period} {P N T U : Finset Plane} {d D A : ℝ}

lemma net_exists (p : Period) (P : Finset Plane) (hd : 0 ≤ d) : ∃ N, Net p d P N := by
  let F := P.powerset.filter fun S => Apart p d S id
  have e : ∅ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
    fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  obtain ⟨N,hN,hm⟩ := F.exists_max_image Finset.card ⟨_,e⟩
  obtain ⟨h,sep⟩ := Finset.mem_filter.mp hN
  have ss := Finset.mem_powerset.mp h
  refine ⟨N,ss,sep,fun x hx => ?_⟩
  by_contra! he
  have hn : x ∉ N := fun h => by simpa using hd.trans_lt (he x h)
  have t : insert x N ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx ss),?_⟩
    intro a ha b hb ne
    rcases Finset.mem_insert.mp ha with rfl|ma <;>
      rcases Finset.mem_insert.mp hb with rfl|mb
    · exact (ne rfl).elim
    · exact he b mb
    · rw [p.sep_symm]; exact he a ma
    exact sep a ma b mb ne
  exact (Finset.card_lt_card (Finset.ssubset_insert hn)).not_ge (hm _ t)

def isolated (p : Period) (A : ℝ) (N : Finset Plane) :=
  N.filter fun x => ∀ y ∈ N, x ≠ y → A < sepDist p x y

lemma old_count (h : Net p d P N) (s : Apart p D U id)
    (hu : U ⊆ P) (ha : 0 ≤ A) (gap : 2*(A+d) ≤ D) :
    2*U.card ≤ N.card + (isolated p A N).card := by
  choose! f hf he using fun x hx => h.cover x (hu (show x ∈ U from hx))
  let V := U.image f
  have vN : V ⊆ N := by
    intro x hx
    obtain ⟨a,ma,rfl⟩ := Finset.mem_image.mp hx
    exact hf a ma
  have far (x) (hx : x ∈ U) (y) (hy : y ∈ U) (ne : x ≠ y) :
      2*A < sepDist p (f x) (f y) := by
    have z : D < sepDist p x y := s _ hx _ hy ne
    have t := he y hy
    rw [p.sep_symm] at t
    linarith [p.sep_triangle x (f x) y,p.sep_triangle (f x) (f y) y,he x hx]
  have card : V.card = U.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy e
    by_contra ne
    have t := far x hx y hy ne
    rw [e,p.sep_self] at t
    linarith
  let B := fun x => N.filter fun z => sepDist p x z ≤ A
  have disj : (V : Set Plane).PairwiseDisjoint B := by
    intro x hx y hy ne
    obtain ⟨a,ma,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,mb,rfl⟩ := Finset.mem_image.mp hy
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    have t := (Finset.mem_filter.mp hz').2
    rw [p.sep_symm] at t
    linarith [p.sep_triangle (f a) z (f b),(Finset.mem_filter.mp hz).2,
      far _ ma _ mb (fun e => ne (congrArg f e))]
  have count : ∑ x ∈ V, (B x).card ≤ N.card := by
    rw [← Finset.card_biUnion disj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
  let I := isolated p A N
  have le : ∑ x ∈ V, 2 ≤ ∑ x ∈ V, ((B x).card + if x ∈ I then 1 else 0) := by
    apply Finset.sum_le_sum
    intro x hx
    have mx := vN hx
    have b : x ∈ B x := Finset.mem_filter.mpr ⟨mx,by simpa using ha⟩
    split
    · have := Finset.card_pos.mpr ⟨x,b⟩
      omega
    next e =>
      have u : ¬ ∀ y ∈ N, x ≠ y → A < sepDist p x y :=
        fun t => e (Finset.mem_filter.mpr ⟨mx,t⟩)
      push Not at u
      obtain ⟨y,my,ne,hy⟩ := u
      exact Finset.one_lt_card.mpr ⟨x,b,y,Finset.mem_filter.mpr ⟨my,hy⟩,ne⟩
  have sub : (V.filter (· ∈ I)) ⊆ I := fun _ h => (Finset.mem_filter.mp h).2
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    smul_eq_mul,smul_eq_mul,mul_one,card,mul_comm] at le
  exact le.trans (Nat.add_le_add count (Finset.card_le_card sub))

lemma net_step (h : Net p d P N) (g : Net p D T U)
    (ha : 0 ≤ A) (gap : 2*(A+d) ≤ D) :
    2*U.card ≤ N.card + (isolated p A N).card + 2*(T \ P).card := by
  have c := old_count h (g.apart.mono (Finset.inter_subset_left (s₂ := P)))
    (Finset.inter_subset_right) ha gap
  have t : U \ P ⊆ T \ P := Finset.sdiff_subset_sdiff g.sub (Finset.Subset.refl P)
  have a := Finset.card_le_card t
  have e := Finset.card_sdiff_add_card_inter U P
  omega

section Series
variable {P N : ℕ → Finset Plane} {d A : ℕ → ℝ}
  (nets : ∀ i, Net p (d i) (P i) (N i)) (mono : Monotone P)
  (pos : ∀ i, 0 ≤ A i) (gap : ∀ i, 2*(A i+d i) ≤ d (i+1))

include nets mono pos gap in
lemma net_sum (j : ℕ) :
    (∑ i ∈ Finset.range (j+1), (N i).card) + (N j).card ≤
      2*(P j).card + ∑ i ∈ Finset.range j, (isolated p (A i) (N i)).card := by
  induction j with
  | zero =>
    simpa [two_mul] using Nat.add_le_add (Finset.card_le_card (nets 0).sub)
      (Finset.card_le_card (nets 0).sub)
  | succ j ih =>
    have step := net_step (nets j) (nets (j+1)) (pos j) (gap j)
    have e := Finset.card_sdiff_add_card_eq_card (mono (show j ≤ j+1 by omega))
    rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    omega

include nets in
lemma final_net {j i : ℕ} (h : 2*d i ≤ d j) :
    (N j).card ≤ (N i).card + (P j \ P i).card := by
  have e := old_count (nets i) ((nets j).apart.mono (Finset.inter_subset_left (s₂ := P i)))
    Finset.inter_subset_right (A := 0) le_rfl (by simpa using h)
  have t : (isolated p 0 (N i)).card ≤ (N i).card := Finset.card_le_card (Finset.filter_subset _ _)
  have a := Finset.card_le_card (Finset.sdiff_subset_sdiff (nets j).sub (Finset.Subset.refl (P i)))
  have eq := Finset.card_sdiff_add_card_inter (N j) (P i)
  omega

end Series
end Orient.Rec
