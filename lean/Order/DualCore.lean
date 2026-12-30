import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A finite family of edges with no degree-one vertex contains a
nonempty collection of edges of even incidence at every vertex. -/
open Finset
open scoped Classical
namespace Orient.Rec.Fibre

variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]

theorem even_core (s : Finset E) (ne : s.Nonempty) (l r : E → V)
    (degree : ∀ v, let n := (s.filter (fun e => l e = v)).card +
      (s.filter (fun e => r e = v)).card; n ≠ 1) :
    ∃ f : E → ZMod 2, f ≠ 0 ∧ (∀ e, e ∉ s → f e = 0) ∧
      ∀ v, ∑ e ∈ univ.filter (fun e => l e = v), f e =
        ∑ e ∈ univ.filter (fun e => r e = v), f e := by
  let T := s.image l ∪ s.image r
  have hl : ∀ e ∈ s, l e ∈ T := fun e he => mem_union_left _ (mem_image_of_mem l he)
  have hr : ∀ e ∈ s, r e ∈ T := fun e he => mem_union_right _ (mem_image_of_mem r he)
  -- Every vertex in T contributes at least two to the incidence count.
  have size : T.card ≤ s.card := by
    have two (v) (hv : v ∈ T) : 2 ≤ (s.filter (fun e => l e = v)).card +
        (s.filter (fun e => r e = v)).card := by
      have h := degree v
      dsimp only at h
      rcases mem_union.mp hv with h₁ | h₂
      · obtain ⟨e, he, eq⟩ := mem_image.mp h₁
        have : 0 < (s.filter (fun e => l e = v)).card :=
          card_pos.mpr ⟨e, mem_filter.mpr ⟨he, eq⟩⟩
        omega
      · obtain ⟨e, he, eq⟩ := mem_image.mp h₂
        have : 0 < (s.filter (fun e => r e = v)).card :=
          card_pos.mpr ⟨e, mem_filter.mpr ⟨he, eq⟩⟩
        omega
    have count := sum_le_sum two
    rw [sum_const, smul_eq_mul, sum_add_distrib,
      ← card_eq_sum_card_fiberwise (s := s) (t := T) (f := l) hl,
      ← card_eq_sum_card_fiberwise (s := s) (t := T) (f := r) hr] at count
    omega
  obtain ⟨e₀, he₀⟩ := ne
  let v₀ := l e₀
  let extend (a : s → ZMod 2) (e : E) := if h : e ∈ s then a ⟨e, h⟩ else 0
  let div (f : E → ZMod 2) (v : V) :=
    (∑ e ∈ univ.filter (fun e => l e = v), f e) -
      ∑ e ∈ univ.filter (fun e => r e = v), f e
  -- Omit one divergence coordinate, since their sum vanishes.
  let boundary (a : s → ZMod 2) (v : T.erase v₀) := div (extend a) v
  have small : Fintype.card (T.erase v₀ → ZMod 2) < Fintype.card (s → ZMod 2) := by
    simp only [Fintype.card_fun, Fintype.card_coe, ZMod.card]
    exact Nat.pow_lt_pow_right (by decide) ((card_erase_lt_of_mem (hl e₀ he₀)).trans_le size)
  obtain ⟨a, b, hab, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt boundary small
  let f := extend a - extend b
  have off (e) (he : e ∉ s) : f e = 0 := by simp [f, extend, he]
  refine ⟨f, ?_, off, ?_⟩
  · intro h
    apply hab
    funext e
    simpa [f, extend, e.property, sub_eq_zero] using congrFun h e.val
  have vanishes (v) (hne : v ≠ v₀) : div f v = 0 := by
    by_cases hv : v ∈ T
    · have same : div (extend a) v = div (extend b) v :=
        congrFun eq ⟨v, mem_erase.mpr ⟨hne, hv⟩⟩
      unfold div at same ⊢
      simp only [f, Pi.sub_apply, sum_sub_distrib]
      rw [sub_sub_sub_comm, same, sub_self]
    have zero (k : E → V) (hk : ∀ e ∈ s, k e ∈ T) :
        ∑ e ∈ univ.filter (fun e => k e = v), f e = 0 := by
      refine sum_eq_zero fun e he => off e fun hs => hv ?_
      exact (mem_filter.mp he).2 ▸ hk e hs
    unfold div
    rw [zero l hl, zero r hr, sub_self]
  have total : ∑ v, div f v = 0 := by
    unfold div
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr ((sum_fiberwise univ l f).trans (sum_fiberwise univ r f).symm)
  rw [sum_eq_single_of_mem v₀ (mem_univ _) (fun v _ => vanishes v)] at total
  intro v
  apply sub_eq_zero.mp
  by_cases h : v = v₀
  · subst v
    exact total
  exact vanishes v h

end Orient.Rec.Fibre
