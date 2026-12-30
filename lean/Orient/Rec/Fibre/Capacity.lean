import Orient.Rec.Fibre.Budget

/-! Counting with variable costs. It is enough to bound the exponential sum on
any finite family separated by the data. Costs are in nats in this file. -/
noncomputable section
open Set Real
open scoped Classical
namespace Orient.Rec.Fibre

variable {α β δ ι : Type}

def Capacity (f : α → β) (c : α → ℝ) :=
  ∀ T : Finset α, InjOn f ↑T → ∑ x ∈ T, exp (-c x) ≤ 1

namespace Capacity
variable {f : α → β} {g : α → δ} {c d : α → ℝ}

lemma weaken (h : Capacity f c) (e : ∀ x y, f x = f y → g x = g y)
    (u : ∀ x, c x ≤ d x) : Capacity g d := by
  intro T ht
  exact (Finset.sum_le_sum (fun x _ => exp_le_exp.mpr (neg_le_neg (u x)))).trans
    (h T (fun x hx y hy w => ht hx hy (e x y w)))

lemma comp (h : Capacity f c) (p : δ → α) : Capacity (f ∘ p) (c ∘ p) := by
  intro T ht
  have inj : InjOn p ↑T := fun _ a _ b e => ht a b (congrArg f e)
  simp only [Function.comp_apply]
  rw [← Finset.sum_image (f := fun x => exp (-c x)) inj]
  apply h
  intro a ha b hb e
  obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,n,rfl⟩ := Finset.mem_image.mp hb
  exact congrArg p (ht m n e)

lemma bounded (S : Finset β) (a : ∀ x, f x ∈ S) {C : ℝ} (u : S.card ≤ exp C) :
    Capacity f (fun _ => C) := by
  intro T ht
  have t := Finset.card_le_card_of_injOn f (fun x _ => a x) ht
  rw [Finset.sum_const,nsmul_eq_mul,exp_neg,← div_eq_mul_inv,div_le_one (by positivity)]
  exact (Nat.cast_le.mpr t).trans u

lemma finite [Fintype β] (f : α → β) : Capacity f (fun _ => log (Fintype.card β)) := by
  apply bounded Finset.univ (fun _ => Finset.mem_univ _)
  rw [Finset.card_univ]
  by_cases h : Fintype.card β = 0
  · simp [h]
  rw [exp_log (by positivity)]

lemma combine (h : Capacity f c) (k : ∀ z,
    Capacity (fun x : {x // f x = z} => g x.val) (fun x => d x.val)) :
    Capacity (fun x => (f x,g x)) (fun x => c x + d x) := by
  intro T m
  let A := T.image f
  let F := fun z => T.filter fun x => f x = z
  have ne (z : A) : (F z.val).Nonempty := by
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp z.property
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,e⟩⟩
  choose a ha lo using fun z : A => (F z.val).exists_min_image c (ne z)
  have eq (z : A) : f (a z) = z.val := (Finset.mem_filter.mp (ha z)).2
  have top : ∑ z : A, exp (-c (a z)) ≤ 1 := by
    apply h.comp a
    intro z _ u _ e
    exact Subtype.ext ((eq z).symm.trans (e.trans (eq u)))
  have fibre (z : A) : ∑ x ∈ F z.val, exp (-d x) ≤ 1 := by
    let P : F z.val → {x // f x = z.val} := fun x => ⟨x.val,(Finset.mem_filter.mp x.property).2⟩
    have e : (∑ x : F z.val, exp (-d x.val)) ≤ 1 := by
      apply (k z.val).comp P
      intro x _ y _ t
      obtain ⟨mx,ex⟩ := Finset.mem_filter.mp x.property
      obtain ⟨my,ey⟩ := Finset.mem_filter.mp y.property
      exact Subtype.ext (m mx my (Prod.ext (ex.trans ey.symm) t))
    exact (Finset.sum_attach (F z.val) (fun x => exp (-d x))).symm.le.trans e
  have split : ∀ x ∈ T, f x ∈ A := fun _ => Finset.mem_image_of_mem _
  rw [← Finset.sum_fiberwise_of_maps_to split,← Finset.sum_attach]
  refine (Finset.sum_le_sum (g := fun z : A => exp (-c (a z))) ?_).trans top
  intro z _
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (fibre z) (exp_pos _).le).trans_eq (mul_one _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [← exp_add,neg_add]
  exact exp_le_exp.mpr (by linarith [lo z x hx])

lemma pair (h : Capacity f c) (k : Capacity g d) :
    Capacity (fun x => (f x,g x)) (fun x => c x + d x) :=
  h.combine fun _ => k.comp Subtype.val

lemma onSet (A : Finset ι) (f : ι → α → β) (c : ι → α → ℝ)
    (m : ∀ i ∈ A, Capacity (f i) (c i))
    (e : ∀ x y, (∀ i ∈ A, f i x = f i y) → g x = g y) :
    Capacity g fun x => ∑ i ∈ A, c i x := by
  induction A using Finset.induction_on generalizing δ g with
  | empty =>
    simp only [Finset.sum_empty]
    exact (finite (fun _ : α => ())).weaken (fun _ _ _ => e _ _ (by simp)) (by simp)
  | @insert i A hi ih =>
    let F (x : α) (j : A) := f j.val x
    have u := ih (g := F) (fun _ h => m _ (Finset.mem_insert_of_mem h))
      (fun x y h => funext fun j => h _ j.property)
    exact ((m i (Finset.mem_insert_self _ _)).pair u).weaken
      (fun x y h => e x y fun j hj => by
        rcases Finset.mem_insert.mp hj with rfl|k
        · exact (Prod.mk.inj h).1
        exact congrFun (Prod.mk.inj h).2 ⟨_,k⟩)
      (fun _ => by rw [Finset.sum_insert hi])

lemma conditional (h : Capacity f c) (k : ∀ x₀,
    Capacity (fun x : {x // f x = f x₀} => g x.val) (fun x => d x.val)) :
    Capacity g (fun x => c x + d x) := by
  have u : ∀ z, Capacity (fun x : {x // f x = z} => g x.val) (fun x => d x.val) := by
    intro z
    by_cases e : ∃ x, f x = z
    · obtain ⟨x,rfl⟩ := e; exact k x
    intro T _
    have t : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x _ => e ⟨_,x.property⟩
    simp [t]
  exact (h.combine u).weaken (fun _ _ e => (Prod.mk.inj e).2) (fun _ => le_rfl)

end Capacity
end Orient.Rec.Fibre
