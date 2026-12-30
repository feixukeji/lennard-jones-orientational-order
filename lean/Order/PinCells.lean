import Order.ForestCode
import Orient.Rec.Fibre.PinOrder

/-! The finest occupied cells determine a finite ordered set in which
the list of pins is monotone. Ordering therefore costs one run length
per occupied cell, independently of the total number of particles. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X Y : Cloud}

def pinCell (r : Run) (j : ℕ) (p : Period) (X : Cloud) (i : Fin (fixed r j p X).card) :=
  toLex (Record.cellIndex p (2^Nat.clog 2 (r.a.M j)) (pin p (r.a.M j) (fixed r j p X) i))

def pinTable (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  Finset.univ.image fun i : Fin (fixed r j p X).card => (i.val,pinCell r j p X i)

def pinLayout (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  (layout r j p X,(fixed r j p X).card,pinTable r j p X)

lemma pin_mem (p : Period) (M : ℕ) (K : Finset Plane) (i : Fin K.card) :
    pin p M K i ∈ K := by
  have h := Finset.mem_image_of_mem (pin p M K) (Finset.mem_univ i)
  rwa [pins] at h

lemma pin_cell_mono (r : Run) (j : ℕ) (p : Period) (X : Cloud) :
    Monotone (pinCell r j p X) := by
  intro i k h
  rcases h.eq_or_lt with rfl|lt
  · exact le_rfl
  have t := key_pin p (r.a.M j) (fixed r j p X) lt
  exact (Prod.Lex.lt_iff.mp t).elim (fun h => h.le) fun h => h.1.le

lemma pinTable_eq (h : pinTable r j p X = pinTable r j p Y)
    {i : Fin (fixed r j p X).card} {k : Fin (fixed r j p Y).card}
    (e : i.val = k.val) : pinCell r j p X i = pinCell r j p Y k := by
  have m : (i.val,pinCell r j p X i) ∈ pinTable r j p X :=
    Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
  rw [h] at m
  obtain ⟨u,_,t⟩ := Finset.mem_image.mp m
  have eq : u = k := Fin.ext ((Prod.mk.inj t).1.trans e)
  subst u
  exact (Prod.mk.inj t).2.symm

private theorem table_capacity {α β : Type} [LinearOrder β]
    {k : α → ℕ} {n : ℕ} (eq : ∀ x, k x = n) (A : Finset β)
    (t : ∀ x, Fin (k x) → β) (mem : ∀ x i, t x i ∈ A) (mono : ∀ x, Monotone (t x)) :
    Capacity (fun x => Finset.univ.image fun i : Fin (k x) => (i.val,t x i))
      fun x => (A.card:ℝ) + k x := by
  let g := fun (x : α) (i : Fin n) => t x (i.cast (eq x).symm)
  have m (x : α) : Monotone (g x) := fun _ _ h => mono x h
  refine (Capacity.ordered A g (fun _ _ => mem _ _) m).weaken ?_ (fun x => by rw [eq])
  have h (x : α) : (Finset.univ.image fun i : Fin (k x) => (i.val,t x i)) =
      Finset.univ.image fun i : Fin n => (i.val,g x i) := by
    ext a
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    exact ⟨fun ⟨i,h⟩ => ⟨i.cast (eq x),h⟩,fun ⟨i,h⟩ => ⟨i.cast (eq x).symm,h⟩⟩
  intro x y v
  rw [h,h,v]

private theorem layer_bound (r : Run) (j : ℕ) (p : Period) (X : Cloud) (γ : ℝ) :
    ((layer p (fixed r j p X) (Nat.clog 2 (r.a.M j))).image toLex).card ≤
      (encode r γ j p X).occupied p (r.a.M j) := by
  let l := Nat.clog 2 (r.a.M j)
  refine Finset.card_image_le.trans ?_
  exact Finset.single_le_sum (s := Finset.range (l+1))
    (f := fun i => (layer p (fixed r j p X) i).card)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self l))

set_option maxHeartbeats 600000 in
theorem pin_layout_capacity {α : Type} {F : α → Cloud} (R : Ready r j)
    (adm : ∀ x, r.admissible j p (F x)) (pred : ∀ x, Predictions r j p (F x))
    (hp : 0 < prec r.a) (hs : prec r.a ≤ 1/1000) (γ : ℝ) :
    Capacity (fun x => pinLayout r j p (F x)) fun x =>
      3 + (layoutCost r.a+1) * (encode r γ j p (F x)).occupied p (r.a.M j) +
        2*(fixed r j p (F x)).card := by
  let k := fun x => (fixed r j p (F x)).card
  let N := fun x => ((encode r γ j p (F x)).occupied p (r.a.M j):ℝ)
  let f := fun x => (layout r j p (F x),k x)
  have h := (layout_capacity R adm pred hp hs γ).pair (Capacity.nat k)
  refine (h.conditional (g := fun x => pinLayout r j p (F x))
    (d := fun x => N x + k x) ?_).weaken (fun _ _ e => e) ?_
  swap
  · intro x
    change (1 + layoutCost r.a*N x + (2 + k x)) + (N x + k x) ≤
      3 + (layoutCost r.a+1)*N x + 2*k x
    linarith
  intro z
  let S := {x // f x = f z}
  let l := Nat.clog 2 (r.a.M j)
  let A := (layer p (fixed r j p (F z)) l).image toLex
  have eq (x : S) : k x.val = k z := (Prod.mk.inj x.property).2
  have tr (x : S) : treeData r j p (F x.val) = treeData r j p (F z) :=
    (Prod.mk.inj (Prod.mk.inj x.property).1).1
  have mem (x : S) (i) : pinCell r j p (F x.val) i ∈ A := by
    unfold A
    rw [← same_layer (tr x) (i := l) le_rfl]
    exact Finset.mem_image_of_mem toLex (Finset.mem_image_of_mem (Record.cellIndex p (2^l))
      (pin_mem p (r.a.M j) _ i))
  have b : Capacity (fun x : S => pinTable r j p (F x.val)) (fun x => (A.card:ℝ) + k x.val) :=
    table_capacity (k := fun x : S => k x.val) eq A (fun x => pinCell r j p (F x.val))
      mem (fun x => pin_cell_mono r j p (F x.val))
  refine b.weaken ?_ ?_
  · intro x y v
    have a := Prod.mk.inj (x.property.trans y.property.symm)
    exact Prod.ext a.1 (Prod.ext a.2 v)
  intro x
  refine add_le_add ?_ le_rfl
  unfold A
  rw [← same_layer (tr x) (i := l) le_rfl]
  exact Nat.cast_le.mpr (layer_bound r j p (F x.val) γ)

end Orient.Rec.Fibre
