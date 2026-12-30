import Orient.Rec.Fibre.Capacity

/-! The four child bits of an occupied cell suffice for the entire first
tree. In particular no factor depending on the number of levels is lost. -/
noncomputable section
open LJ Set Real
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {α β : Type}

lemma Capacity.subsets (f : α → Finset β) (S : Finset β) (h : ∀ x, f x ⊆ S) :
    Capacity f fun _ => (S.card : ℝ) := by
  refine Capacity.bounded S.powerset (fun x => Finset.mem_powerset.mpr (h x)) ?_
  rw [Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat,show (S.card:ℝ) = S.card*1 by simp,
    exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _

def quarters (z : Lattice) : Finset Lattice :=
  (Finset.Icc (2*z.1) (2*z.1+1)) ×ˢ Finset.Icc (2*z.2) (2*z.2+1)

lemma quarters_card (z) : (quarters z).card = 4 := by
  simp [quarters,Int.card_Icc,show ∀ z : ℤ, 2*z+1+1-2*z = 2 by intro; ring]

def layer (p : Period) (K : Finset Plane) (i : ℕ) := K.image (Record.cellIndex p (2^i))

lemma next_layer (p : Period) (K : Finset Plane) (i) :
    layer p K (i+1) ⊆ (layer p K i).biUnion quarters := by
  have e (x : ℝ) : ⌊((2^(i+1):ℕ):ℝ)*x/p.L⌋ ∈
      Finset.Icc (2*⌊((2^i:ℕ):ℝ)*x/p.L⌋) (2*⌊((2^i:ℕ):ℝ)*x/p.L⌋+1) := by
    rw [Finset.mem_Icc]
    push_cast
    let y := (2:ℝ)^i*x/p.L
    rw [show (2:ℝ)^(i+1)*x/p.L = 2*y by unfold y; rw [pow_succ]; ring]
    have l : 2*⌊y⌋ ≤ ⌊2*y⌋ := Int.le_floor.mpr (by push_cast; linarith [Int.floor_le y])
    have u : ⌊2*y⌋ < 2*⌊y⌋+2 := Int.floor_lt.mpr (by push_cast; linarith [Int.lt_floor_add_one y])
    exact ⟨l,by change ⌊2*y⌋ ≤ 2*⌊y⌋+1; omega⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem (Record.cellIndex p (2^i)) hx,
    Finset.mem_product.mpr ⟨e (p.u x),e (p.v x)⟩⟩

lemma capacity_layers {f : ℕ → α → Finset Lattice} (a : ∀ x, f 0 x ⊆ {(0,0)})
    (b : ∀ i x, f (i+1) x ⊆ (f i x).biUnion quarters) (n : ℕ) :
    Capacity (fun x => (Finset.range (n+1)).image fun i => (i,f i x))
      (fun x => 1+4*∑ i ∈ Finset.range n, ((f i x).card:ℝ)) := by
  induction n with
  | zero =>
    exact (Capacity.subsets _ _ a).weaken (fun x y e => by simp [e]) (by simp)
  | succ n ih =>
    have old (x y) (h : ((Finset.range (n+1)).image fun i => (i,f i x)) =
        ((Finset.range (n+1)).image fun i => (i,f i y))) : f n x = f n y := by
      have t := Finset.mem_image_of_mem (fun i => (i,f i x))
        (Finset.mem_range.mpr (Nat.lt_succ_self n))
      rw [h] at t
      obtain ⟨i,_,e⟩ := Finset.mem_image.mp t
      obtain ⟨rfl,k⟩ := Prod.mk.inj e
      exact k.symm
    have d (z) : Capacity (fun x : {x // ((Finset.range (n+1)).image fun i => (i,f i x)) = z} =>
        f (n+1) x.val) (fun x => 4*((f n x.val).card:ℝ)) := by
      let S := {x // ((Finset.range (n+1)).image fun i => (i,f i x)) = z}
      rcases isEmpty_or_nonempty S with e|t
      · intro T _
        rw [show T = ∅ from Finset.eq_empty_iff_forall_notMem.mpr fun x _ => e.false x]; simp
      let u : S := Classical.choice t
      have m (x : S) : f n x.val = f n u.val := old _ _ (x.property.trans u.property.symm)
      have h (x : S) : f (n+1) x.val ⊆ (f n u.val).biUnion quarters := by rw [← m x]; exact b _ _
      refine (Capacity.subsets _ _ h).weaken (fun _ _ e => e) (fun x => ?_)
      rw [m x]
      have t : ((f n u.val).biUnion quarters).card ≤ ∑ i ∈ f n u.val, (quarters i).card :=
        Finset.card_biUnion_le
      simp only [quarters_card,Finset.sum_const,smul_eq_mul] at t
      rw [mul_comm]
      exact_mod_cast t
    exact (ih.combine (g := f (n+1)) (d := fun x => 4*((f n x).card:ℝ)) d).weaken (fun x y e => by
      rw [Finset.range_add_one,Finset.image_insert,Finset.image_insert,(Prod.mk.inj e).1,(Prod.mk.inj e).2])
      (fun x => by rw [Finset.sum_range_succ]; linarith)

variable {p : Period} {r : Run} {j : ℕ}

def treeData (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  (Finset.range (Nat.clog 2 (r.a.M j)+1)).image fun i => (i,layer p (fixed r j p X) i)

lemma tree_capacity {X : α → Cloud} (h : ∀ x, r.admissible j p (X x)) (γ : ℝ) :
    Capacity (fun x => treeData r j p (X x)) fun x =>
      1+4*((encode r γ j p (X x)).occupied p (r.a.M j):ℝ) := by
  let f := fun i x => layer p (fixed r j p (X x)) i
  have a (x) : f 0 x ⊆ {(0,0)} := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨u,v⟩ := (p.mem_iff _).mp (fixed_domain (h x) hy)
    change (⌊((2^0:ℕ):ℝ)*p.u y/p.L⌋,⌊((2^0:ℕ):ℝ)*p.v y/p.L⌋) ∈ _
    simp [Int.floor_eq_zero_iff.mpr u,Int.floor_eq_zero_iff.mpr v]
  apply (capacity_layers a (fun _ _ => next_layer _ _ _) (Nat.clog 2 (r.a.M j))).weaken
  · exact fun _ _ e => e
  intro x
  unfold Record.occupied
  rw [Nat.cast_sum,Finset.sum_range_succ]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (by norm_num))

lemma same_layer {X Y} (h : treeData r j p X = treeData r j p Y) {i} (hi : i ≤ Nat.clog 2 (r.a.M j)) :
    layer p (fixed r j p X) i = layer p (fixed r j p Y) i := by
  have m := Finset.mem_image_of_mem (fun k => (k,layer p (fixed r j p X) k))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  change (i,layer p (fixed r j p X) i) ∈ treeData r j p X at m
  rw [h] at m
  obtain ⟨l,_,e⟩ := Finset.mem_image.mp m
  obtain ⟨rfl,k⟩ := Prod.mk.inj e
  exact k.symm

end Orient.Rec.Fibre
