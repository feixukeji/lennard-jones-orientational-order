import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.ByContra

open Finset
open scoped Classical
namespace Orient.Rec.Fibre

theorem two_coordinates {E : Type} [Fintype E] [DecidableEq E] (V : Set (E → ZMod 2))
    (zero : 0 ∈ V) (sub : ∀ f ∈ V, ∀ g ∈ V, f-g ∈ V)
    (size : Fintype.card V ≤ 4) :
    ∃ s : Finset E, s.card ≤ 2 ∧ ∀ f ∈ V, (∀ i ∈ s, f i = 0) → f = 0 := by
  by_contra! bad
  obtain ⟨f, hf, _, fne⟩ := bad ∅ (by simp)
  obtain ⟨i, fi⟩ : ∃ i, f i ≠ 0 := Function.ne_iff.mp fne
  obtain ⟨g, hg, zg, gne⟩ := bad {i} (by simp)
  have gi := zg i (by simp)
  obtain ⟨j, gj⟩ : ∃ j, g j ≠ 0 := Function.ne_iff.mp gne
  obtain ⟨h, hh, zh, hne⟩ := bad {i, j} card_le_two
  have hi := zh i (by simp)
  have hj := zh j (by simp)
  have sep {u v : E → ZMod 2} {k : E} (hu : u k ≠ 0) (hv : v k = 0) : u ≠ v :=
    fun e => hu ((congrFun e k).trans hv)
  have di : (f - g) i ≠ 0 := by rwa [Pi.sub_apply, gi, sub_zero]
  have five : ({f - g, f, g, h, 0} : Finset (E → ZMod 2)).card = 5 := by
    have first : f ∉ ({g, h, 0} : Finset (E → ZMod 2)) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨sep fi gi, sep fi hi, fne⟩
    have second : f - g ∉ ({f, g, h, 0} : Finset (E → ZMod 2)) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun e => gne (sub_eq_self.mp e), sep di gi, sep di hi, sub_ne_zero.mpr (sep fi gi)⟩
    rw [card_insert_of_notMem second, card_insert_of_notMem first,
      card_triple_eq_three_iff.mpr ⟨sep gj hj, gne, hne⟩]
  have incl : ({f - g, f, g, h, 0} : Finset (E → ZMod 2)) ⊆ V.toFinset := by
    simp only [insert_subset_iff, singleton_subset_iff, Set.mem_toFinset]
    exact ⟨sub f hf g hg, hf, hg, hh, zero⟩
  have bound := card_le_card incl
  rw [five, Set.toFinset_card] at bound
  exact (by decide : ¬(5 : ℕ) ≤ 4) (bound.trans size)

end Orient.Rec.Fibre
