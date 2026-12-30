import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi

noncomputable section
open Finset
open scoped Classical
namespace Orient.Rec.Fibre

abbrev Grid (N : ℕ) := ZMod N × ZMod N
abbrev Bonds (N : ℕ) := Grid N × Bool

def East {N : ℕ} (v : Grid N) : Grid N := (v.1+1,v.2)
def North {N : ℕ} (v : Grid N) : Grid N := (v.1,v.2+1)
def ClosedGrid {N : ℕ} (f : Bonds N → ZMod 2) :=
  ∀ v : Grid N, f (v,false) + f (East v,true) = f (v,true) + f (North v,false)

private lemma cycle_induction {N : ℕ} [NeZero N] {P : ZMod N → Prop}
    (base : P 0) (step : ∀ i, P i → P (i+1)) : ∀ i, P i := by
  intro i
  obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective i
  induction n with
  | zero => simpa using base
  | succ n ih => rw [Nat.cast_succ]; exact step _ ih

private def prefixSum {N : ℕ} (a : ZMod N → ZMod 2) (i : ZMod N) :=
  ∑ k ∈ range i.val, a k

private lemma prefixSum_succ {N : ℕ} [NeZero N] (a : ZMod N → ZMod 2)
    (total : ∑ i, a i = 0) (i : ZMod N) :
    prefixSum a (i+1) = prefixSum a i + a i := by
  have full : ∑ k ∈ range N, a k = 0 := by
    refine Eq.trans ?_ total
    exact sum_bij' (fun k _ => (k : ZMod N)) (fun j _ => j.val)
      (fun _ _ => mem_univ _) (fun j _ => mem_range.mpr j.val_lt)
      (fun _ hk => ZMod.val_natCast_of_lt (mem_range.mp hk))
      (fun j _ => ZMod.natCast_zmod_val j) (fun _ _ => rfl)
  -- The endpoint N represents zero, including when the cycle has length one.
  have endpoint (n : ℕ) (hn : n ≤ N) :
      prefixSum a (n : ZMod N) = ∑ k ∈ range n, a k := by
    rcases hn.eq_or_lt with rfl | lt
    · rw [ZMod.natCast_self,full]
      simp [prefixSum]
    · rw [prefixSum,ZMod.val_natCast_of_lt lt]
  have e := endpoint (i.val+1) i.val_lt
  rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val,sum_range_succ,
    ZMod.natCast_zmod_val] at e
  exact e

theorem grid_primitive {N : ℕ} [NeZero N] (f : Bonds N → ZMod 2) (h : ClosedGrid f)
    (x : ∑ i : ZMod N, f ((i,0),false) = 0)
    (y : ∑ j : ZMod N, f ((0,j),true) = 0) :
    ∃ g : Grid N → ZMod 2, ∀ v, f (v,false) = g (East v) - g v ∧
      f (v,true) = g (North v) - g v := by
  let H (i j : ZMod N) := f ((i,j),false)
  let V (i j : ZMod N) := f ((i,j),true)
  have square (i j) : H i j + V (i+1) j = V i j + H i (j+1) := h (i,j)
  -- Summing the square identities cancels the horizontal edges in each column.
  have columns : ∀ i, ∑ j, V i j = 0 := by
    refine cycle_induction y ?_
    intro i hi
    have shift : (∑ j, H i (j+1)) = ∑ j, H i j :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (H i)
    have e := sum_congr (s₁ := univ) rfl (fun j _ => square i j)
    rw [sum_add_distrib,sum_add_distrib,shift,hi,zero_add] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  -- Integrate across row zero, then up the column of the target vertex.
  let g (i j : ZMod N) := prefixSum (fun k => H k 0) i + prefixSum (V i) j
  have north (i j) : g i (j+1) = g i j + V i j := by
    unfold g
    rw [prefixSum_succ _ (columns i),add_assoc]
  have east (i) : ∀ j, g (i+1) j = g i j + H i j := by
    refine cycle_induction ?_ ?_
    · have base (k) : g k 0 = prefixSum (fun t => H t 0) k := by simp [g,prefixSum]
      rw [base,base]
      exact prefixSum_succ _ x i
    intro j ih
    rw [north,north,ih,add_assoc (g i j),square,← add_assoc (g i j)]
  exact ⟨fun v => g v.1 v.2,fun v =>
    ⟨eq_sub_iff_add_eq'.mpr (east v.1 v.2).symm,
      eq_sub_iff_add_eq'.mpr (north v.1 v.2).symm⟩⟩

end Orient.Rec.Fibre
