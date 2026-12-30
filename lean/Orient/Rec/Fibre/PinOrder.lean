import Orient.Rec.Fibre.Sparse
import Orient.Rec.Fibre.PinEvents

noncomputable section
open LJ Set Real
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {α β : Type}

lemma Capacity.ordered [LinearOrder β] (S : Finset β) {n : ℕ} (f : α → Fin n → β)
    (mem : ∀ a i, f a i ∈ S) (m : ∀ a, Monotone (f a)) :
    Capacity f fun _ => (S.card:ℝ)+n := by
  let count (a : α) (x : β) := (Finset.univ.filter fun i => f a i = x).card
  have size (a) : ∑ x ∈ S, count a x = n := by
    have t := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n)))
      (t := S) (g := f a) (fun i _ => mem a i) (fun _ => (1:ℕ))
    simpa [count] using t
  have inject (a b) (e : ∀ x ∈ S, count a x = count b x) : f a = f b := by
    have le (a b) (e : ∀ x ∈ S, count a x = count b x) (i) : f a i ≤ f b i := by
      by_contra! h
      let W := S.filter (· ≤ f b i)
      let V := fun a => Finset.univ.filter fun j => f a j ≤ f b i
      have s (a) : (V a).card = ∑ x ∈ W, count a x := by
        have t := Finset.sum_fiberwise_of_maps_to (s := V a)
          (t := W) (g := f a) (fun j hj => Finset.mem_filter.mpr ⟨mem a j,(Finset.mem_filter.mp hj).2⟩)
          (fun _ => (1:ℕ))
        simp only [Finset.sum_const,smul_eq_mul,mul_one] at t
        rw [← t]
        apply Finset.sum_congr rfl
        intro x hx
        have u := (Finset.mem_filter.mp hx).2
        unfold count V
        congr 1
        ext j; simp; grind
      have g : V a ⊆ Finset.Iio i := by
        intro j hj
        exact Finset.mem_Iio.mpr (lt_of_not_ge fun u =>
          h.not_ge ((m a u).trans (Finset.mem_filter.mp hj).2))
      have u : Finset.Iic i ⊆ V b :=
        fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,m b (Finset.mem_Iic.mp hj)⟩
      have t : (V a).card = (V b).card := by
        rw [s,s]; exact Finset.sum_congr rfl fun _ hx => e _ (Finset.mem_filter.mp hx).1
      have k := (Finset.card_le_card u).trans (t.ge.trans (Finset.card_le_card g))
      simp at k
    exact funext fun i => le_antisymm (le a b e i) (le b a (fun x hx => (e x hx).symm) i)
  have capacities (x : β) : Capacity (fun a => count a x) (fun a => 1+((count a x):ℝ)) := by
    intro T ht
    have v : T.image (fun a => count a x) ⊆ Finset.range (1+∑ a ∈ T, count a x) := by
      intro y hy
      obtain ⟨a,m,rfl⟩ := Finset.mem_image.mp hy
      have := Finset.single_le_sum (f := fun a => count a x) (fun _ _ => Nat.zero_le _) m
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_image (f := fun i : ℕ => exp (-(1+i))) ht]
    refine (Finset.sum_le_sum_of_subset_of_nonneg v (fun _ _ _ => (exp_pos _).le)).trans ?_
    generalize 1 + ∑ a ∈ T, count a x = k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      have e (i : ℕ) : exp (-(1+((i+1:ℕ):ℝ))) = exp (-(1+i))*exp (-1) := by
        rw [← exp_add]; push_cast; congr 1; ring
      simp_rw [e]
      rw [← Finset.sum_mul,Nat.cast_zero,add_zero,exp_neg,← div_eq_mul_inv]
      have w := Real.exp_one_gt_d9
      field_simp
      linarith
  refine (Capacity.onSet S (fun i a => count a i) (fun i a => 1+(count a i:ℝ))
    (fun i _ => capacities i) inject).weaken (fun _ _ e => e) ?_
  intro x
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,← Nat.cast_sum,size]

end Orient.Rec.Fibre
