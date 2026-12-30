import Order.PinCells
import Order.PinSum
import Order.NearLabels
import Order.WitnessLetters

/-! Coding the fixed-point labels, failures, selected scales, initial spokes
and tests. The conditional alphabet at a pin uses only the stopping cells
and the address of the pin in the finest occupied grid. -/
noncomputable section
open LJ Set Real Filter
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {α : Type} {F : α → Cloud}

def pinCost (a : Params) : ℝ := 1+611*(35^2*(grid a).card:ℝ)

private lemma local_capacity (R : Ready r j) (adm : ∀ x, r.admissible j p (F x))
    (ok : ∀ x, AtlasOK r j p (F x)) (hp : 0 < prec r.a) {u : α → Plane}
    (pinx : ∀ x, u x ∈ fixed r j p (F x))
    {K : Finset Plane} (same : ∀ x, leaves r.a (r.a.M j) p (fixed r j p (F x)) =
      leaves r.a (r.a.M j) p K) {z : Plane}
    (cell : ∀ x, Record.cellIndex p (2^Nat.clog 2 (r.a.M j)) (u x) =
      Record.cellIndex p (2^Nat.clog 2 (r.a.M j)) z) :
    Capacity (fun x => details r j p (F x) (u x))
      fun x => pinCost r.a + chargeAt r j p (F x) (u x) := by
  let S := nearLabels r j p (leaves r.a (r.a.M j) p K) z
  let A := fun x => entries r j p (F x)
  let B := fun x => (selections r j p (F x)).filter (·.1 = u x)
  let f := fun x (y : Plane × ℕ) => (y.2,witness r j p (F x) (u x) y.2)
  have mem (x) (y) (m : y ∈ (F x).image Prod.fst) (d : sepDist p y (u x) ≤ 3*r.spacing j) :
      first p (A x) y ∈ S := by
    have t := label_near R (adm x) (ok x) hp (pinx x) (cell x) m d
    rw [same] at t
    exact t
  have base (x) : first p (A x) (u x) ∈ S := mem x _ (fixed_subset (pinx x))
    (by rw [p.sep_self]; linarith [spacing_pos (adm x)])
  have test (x) (t) (m : t ∈ (B x).image (f x)) : t.2 ∈ letters S := by
    obtain ⟨⟨y,k⟩,h,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨a,b⟩ := Finset.mem_filter.mp h
    change y = u x at b
    subst y
    exact witness_letter R (adm x) a S (mem x)
  have h₁ := Capacity.bounded S base (C := S.card) (by linarith [Real.add_one_le_exp S.card])
  have h₂ := Capacity.finite (fun x => decide (u x ∈ failures r j p (F x)))
  have h₃ := Capacity.labels (letters S) (f := fun x => (B x).image (f x)) test
  refine (h₁.pair (h₂.pair h₃)).weaken (fun _ _ e => e) ?_
  intro x
  have inj : InjOn (f x) ↑(B x) := by
    intro a ha b hb e
    exact Prod.ext (((Finset.mem_filter.mp ha).2).trans (Finset.mem_filter.mp hb).2.symm)
      (congrArg Prod.fst e)
  rw [Finset.sum_image inj,Fintype.card_bool,Nat.cast_ofNat]
  have count : (S.card:ℝ) ≤ 35^2*(grid r.a).card := by
    exact_mod_cast nearLabels_card r j p K z
  have l : ((letters S).card:ℝ) = 610*S.card := by
    simp [letters,Finset.card_product]; ring
  change (S.card:ℝ) + (log 2 + ((letters S).card + chargeAt r j p (F x) (u x))) ≤ _
  unfold pinCost
  linarith only [l,count,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private lemma total_charge {n : ℕ} (X : Cloud)
    (e : (fixed r j p X).card = n) (γ : ℝ) (d : ℕ) :
    ∑ i : Fin n, (pinCost r.a + chargeAt r j p X
      (pin p (r.a.M j) (fixed r j p X) (i.cast e.symm))) ≤
        pinCost r.a * (fixed r j p X).card + 2*(encode r γ j p X).W d := by
  subst n
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    Fintype.card_fin,mul_comm]
  exact add_le_add le_rfl (pin_sum r j p X γ d)

private lemma cast_value {m n : ℕ} (e : m = n) (i : Fin m) : (i.cast e).val = i.val := rfl

private lemma cast_image {m n : ℕ} {β : Type} [DecidableEq β] (e : m = n)
    (g : Fin m → β) :
    (Finset.univ.image fun i : Fin m => (i.val,g i)) =
      Finset.univ.image fun i : Fin n => (i.val,g (i.cast e.symm)) := by
  subst n
  rfl

set_option maxHeartbeats 1000000 in
theorem selection_capacity (R : Ready r j) (adm : ∀ x, r.admissible j p (F x))
    (ok : ∀ x, AtlasOK r j p (F x)) (pr : ∀ x, Predictions r j p (F x))
    (hp : 0 < prec r.a) (hs : prec r.a ≤ 1/1000) (γ : ℝ) :
    Capacity (fun x => (pinLayout r j p (F x), marks r j p (F x))) fun x =>
      3 + (layoutCost r.a+1) * (encode r γ j p (F x)).occupied p (r.a.M j) +
        (pinCost r.a+2)*(fixed r j p (F x)).card + 2*W r j p (F x) := by
  let k := fun x => (fixed r j p (F x)).card
  let f := fun x => pinLayout r j p (F x)
  have h := pin_layout_capacity R adm pr hp hs γ
  refine (h.conditional (g := fun x => (f x,marks r j p (F x)))
    (d := fun x => pinCost r.a*k x + 2*W r j p (F x)) ?_).weaken (fun _ _ e => e)
    (fun x => by unfold k; linarith)
  intro z
  let S := {x // f x = f z}
  let K := fixed r j p (F z)
  have eq (x : S) : k x.val = k z := (Prod.mk.inj (Prod.mk.inj x.property).2).1
  have same (x : S) : leaves r.a (r.a.M j) p (fixed r j p (F x.val)) =
      leaves r.a (r.a.M j) p K :=
    (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj x.property).1).2).1
  let u := fun (i : Fin (k z)) (x : S) =>
    pin p (r.a.M j) (fixed r j p (F x.val)) (i.cast (eq x).symm)
  let row := fun i (x : S) => details r j p (F x.val) (u i x)
  let c := fun i (x : S) => pinCost r.a + chargeAt r j p (F x.val) (u i x)
  have a (i : Fin (k z)) : Capacity (row i) (c i) := by
    refine local_capacity (F := fun x : S => F x.val) (u := u i) R (fun x => adm x.val)
      (fun x => ok x.val) hp (fun x => pin_mem p (r.a.M j) (fixed r j p (F x.val))
        (i.cast (eq x).symm)) same
      (z := pin p (r.a.M j) K i) ?_
    intro x
    have tab : pinTable r j p (F x.val) = pinTable r j p (F z) :=
      (Prod.mk.inj (Prod.mk.inj x.property).2).2
    have et := pinTable_eq (r := r) (j := j) (p := p) (X := F x.val) (Y := F z)
      (i := i.cast (eq x).symm) (k := i) tab (cast_value (eq x).symm i)
    exact congrArg (ofLex : Lex Lattice → Lattice) et
  let G := fun x : S => Finset.univ.image fun i : Fin (k z) => (i.val,row i x)
  have e (x : S) : marks r j p (F x.val) = G x := by
    exact cast_image (eq x) (fun i =>
      details r j p (F x.val) (pin p (r.a.M j) (fixed r j p (F x.val)) i))
  refine (Capacity.onSet (g := G) Finset.univ row c (fun i _ => a i) ?_).weaken ?_ ?_
  · intro x y b
    exact Finset.image_congr fun i hi => Prod.ext rfl (b i hi)
  · intro x y b
    exact Prod.ext (x.property.trans y.property.symm) ((e x).trans (b.trans (e y).symm))
  intro x
  exact total_charge (r := r) (j := j) (p := p) (F x.val) (eq x) 1
    (failed p (r.spacing j) (r.a.tol j) (F x.val))

end Orient.Rec.Fibre
