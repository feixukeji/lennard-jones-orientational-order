import Order.MarkedBound

/-! Partial derivatives of one root insertion, with zero entries at
all absent labels. No derivatives in the position of the root occur. -/
noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Vib
open Concrete

def rootFirst (U : Correction) (z : Patch) (i : Lattice) (d : Fin 2) (S : Finset Lattice) :=
  firstAt U z (insert 0 S) i d - firstAt U z S i d

def rootSecond (U : Correction) (z : Patch) (i : Lattice) (d : Fin 2) (j : Lattice) (b : Fin 2)
    (S : Finset Lattice) :=
  secondAt U z (insert 0 S) i d j b - secondAt U z S i d j b

def W₁ (z : Patch) (i : Lattice) := anchored ![z i]
def W₂ (z : Patch) (i j : Lattice) := anchored ![z i,z j]
def W₃ (z : Patch) (i j k : Lattice) := anchored ![z i,z j,z k]

variable {U : Correction} {η δ : ℝ} {z : Patch} {i j k : Lattice} {S : Finset Lattice}

lemma rootFirst_off (U : Correction) (z : Patch) {d : Fin 2} (ni : i ≠ 0) (h : i ∉ S) :
    rootFirst U z i d S = 0 := by
  rw [rootFirst,firstAt_off _ _ _ _ _ (by simp [ni,h]),firstAt_off _ _ _ _ _ h,sub_self]

lemma rootSecond_off (U : Correction) (z : Patch) {d b : Fin 2} (ni : i ≠ 0) (nj : j ≠ 0)
    (h : i ∉ S ∨ j ∉ S) : rootSecond U z i d j b S = 0 := by
  rw [rootSecond,secondAt_off _ _ _ _ _ _ _ (by simpa [ni,nj] using h),
    secondAt_off _ _ _ _ _ _ _ h,sub_self]

lemma rootFirst_bound (h : PlaneNorm η U δ) (hd : 0 ≤ δ) (hz : z 0 = 0)
    (hs : 0 ∉ S) (sep : Apart η z (insert 0 S)) (ni : i ≠ 0) (d : Fin 2) :
    |rootFirst U z i d S| ≤ δ * W₁ z i := by
  by_cases mi : i ∈ S
  swap
  · rw [rootFirst_off _ _ ni mi,abs_zero]
    exact mul_nonneg hd (anchored_nn _)
  let o : Fin 2 → Mark := ![(0,none),(i,some d)]
  have w := patch_bound h sep o (by decide) (by decide)
    (by intro k; fin_cases k <;> simp [o,mi])
    (by intro a b; fin_cases a <;> fin_cases b <;> simp [o,ni,ni.symm])
  have e : (fun k => z (o k).1) = Fin.cons (0 : Plane) ![z i] := by
    funext k; fin_cases k <;> first | exact hz | rfl
  rw [e,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero] at w
  change |firstAt U z (insert 0 S) i d - firstAt U z ((insert 0 S).erase 0) i d| ≤ _ at w
  rwa [erase_insert hs] at w

lemma rootSecond_bound (h : PlaneNorm η U δ) (hd : 0 ≤ δ) (hz : z 0 = 0)
    (hs : 0 ∉ S) (sep : Apart η z (insert 0 S)) (ni : i ≠ 0) (nj : j ≠ 0) (d b : Fin 2) :
    |rootSecond U z i d j b S| ≤ δ * W₂ z i j := by
  by_cases mem : i ∈ S ∧ j ∈ S
  swap
  · rw [rootSecond_off _ _ ni nj (not_and_or.mp mem),abs_zero]
    exact mul_nonneg hd (anchored_nn _)
  let o : Fin 3 → Mark := ![(0,none),(i,some d),(j,some b)]
  have w := patch_bound h sep o (by decide) (by decide)
    (by intro k; fin_cases k <;> simp [o,mem])
    (by intro a c; fin_cases a <;> fin_cases c <;> simp [o,ni.symm,nj.symm])
  have e : (fun k => z (o k).1) = Fin.cons (0 : Plane) ![z i,z j] := by
    funext k; fin_cases k <;> first | exact hz | rfl
  rw [e,List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero] at w
  change |secondAt U z (insert 0 S) i d j b -
    secondAt U z ((insert 0 S).erase 0) i d j b| ≤ _ at w
  rwa [erase_insert hs] at w

end Orient.Vib
