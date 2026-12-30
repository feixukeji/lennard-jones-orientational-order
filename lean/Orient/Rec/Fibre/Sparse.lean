import Orient.Rec.Fibre.Tree

noncomputable section
open LJ Set Real
open scoped Classical
namespace Orient.Rec.Fibre

namespace Capacity
variable {α β : Type}

lemma sparse (f : α → Finset β) (c : β → ℝ) (C : ℝ)
    (h : ∀ S : Finset β, (∀ y ∈ S, ∃ x, y ∈ f x) → ∑ y ∈ S, exp (-c y) ≤ C) :
    Capacity f fun x => C + ∑ y ∈ f x, c y := by
  intro T ht
  let S := T.biUnion f
  have m : T.image f ⊆ S.powerset := by
    intro A ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_powerset.mpr (Finset.subset_biUnion_of_mem f hx)
  have a : ∑ y ∈ S, exp (-c y) ≤ C := h S fun _ hy => by
    obtain ⟨x,_,t⟩ := Finset.mem_biUnion.mp hy
    exact ⟨x,t⟩
  have e (A : Finset β) : exp (-(C+∑ y ∈ A, c y)) = (∏ y ∈ A, exp (-c y))/exp C := by
    rw [← exp_sum,Finset.sum_neg_distrib,← exp_sub,show -(C+∑ y ∈ A, c y) =
      -(∑ y ∈ A, c y)-C by ring]
  simp_rw [e]
  rw [← Finset.sum_div,div_le_one (by positivity),← Finset.sum_image (f := fun A =>
    ∏ y ∈ A, exp (-c y)) ht]
  refine (Finset.sum_le_sum_of_subset_of_nonneg m (fun _ _ _ => by positivity)).trans ?_
  rw [← Finset.prod_one_add]
  apply le_trans _ (exp_le_exp.mpr a)
  rw [exp_sum]
  gcongr
  rw [add_comm]; exact Real.add_one_le_exp _

lemma labels (S : Finset β) {f : α → Finset (ℕ × β)}
    (m : ∀ a, ∀ t ∈ f a, t.2 ∈ S) :
    Capacity f fun a => S.card + ∑ t ∈ f a, (1+(t.1:ℝ)) := by
  apply sparse f (fun t => 1+(t.1:ℝ))
  intro U hu
  have t : ∀ u ∈ U, u.2 ∈ S := by
    intro u h
    obtain ⟨a,ha⟩ := hu _ h
    exact m a _ ha
  let n := 1 + ∑ i ∈ U, i.1
  have sub : U ⊆ Finset.range n ×ˢ S := by
    intro u h
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by
      have := Finset.single_le_sum (s := U) (f := Prod.fst) (fun _ _ => Nat.zero_le _) h
      unfold n; omega),t _ h⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => (exp_pos _).le)).trans ?_
  have z : ∑ i ∈ Finset.range n, exp (-(1+(i:ℝ))) ≤ 1 := by
    generalize n = r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ']
      have e (i : ℕ) : exp (-(1+((i+1:ℕ):ℝ))) = exp (-(1+i))*exp (-1) := by
        rw [← exp_add]; push_cast; congr 1; ring
      simp_rw [e]
      rw [← Finset.sum_mul,Nat.cast_zero,add_zero,exp_neg,← div_eq_mul_inv]
      have w := Real.exp_one_gt_d9
      field_simp
      linarith
  rw [Finset.sum_product]
  simp only [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) z

lemma nat (f : α → ℕ) : Capacity f fun x => 2+f x := by
  let F := fun x : α => ({(f x,())} : Finset (ℕ × Unit))
  have h := labels (f := F) {()} (by simp [F])
  refine h.weaken (fun _ _ e => by simpa [F] using e) (fun x => ?_)
  simp [F]; linarith

lemma int (f : α → ℤ) : Capacity f fun x => 3+|(f x:ℝ)| := by
  have h := (nat (fun x => (f x).natAbs)).pair
    (finite (fun x => decide (0 ≤ f x)))
  refine h.weaken (fun x y e => ?_) (fun x => ?_)
  · simp only [Prod.mk.injEq,decide_eq_decide] at e
    omega
  have e : ((f x).natAbs:ℝ) = |(f x:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  simp only [Fintype.card_bool,Nat.cast_ofNat,e]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end Capacity
end Orient.Rec.Fibre
