import Order.EntryChanges
import Order.RepeatMark

/-! An insertion differentiated at its own site reduces to the term
with that site present. A duplicate vertex restores the common tree. -/
noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Vib
open Concrete

variable {U : Correction} {η δ : ℝ} {z : Patch} {i j k : Lattice} {S : Finset Lattice}

private lemma duplicate (z : Patch) (i : Lattice) : W₁ z i ≤ 4*W₂ z i i := by
  let f : Fin 2 → Fin 3 := ![0,2]
  have t := extra_mark (r := 1) (s := 2) (Fin.cons (0:Plane) ![z i])
    (Fin.cons (0:Plane) ![z i,z i]) f (by decide +revert) rfl
    (by intro q; fin_cases q <;> rfl)
    (by intro q; fin_cases q <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩)
  norm_num only [Nat.cast_one,show (1+1:ℝ)^2 = 4 by norm_num] at t
  exact t

private lemma repeat_first (z : Patch) (i j k : Lattice) (h : i = j ∨ i = k) :
    W₂ z j k ≤ 27*W₃ z i j k := by
  let f : Fin 3 → Fin 4 := ![0,2,3]
  have t := extra_mark (r := 2) (s := 3) (Fin.cons (0:Plane) ![z j,z k])
    (Fin.cons (0:Plane) ![z i,z j,z k]) f (by decide +revert) rfl
    (by intro q; fin_cases q <;> rfl) (by
      intro q
      fin_cases q
      · exact ⟨0,rfl⟩
      · rcases h with rfl|rfl
        · exact ⟨1,rfl⟩
        exact ⟨2,rfl⟩
      · exact ⟨1,rfl⟩
      exact ⟨2,rfl⟩)
  rw [show ((2:ℕ):ℝ)+1 = 3 by norm_num,show (3:ℝ)^(2+1) = 27 by norm_num] at t
  exact t

lemma first_change (h : PlaneNorm η U δ) (hd : 0 ≤ δ) (hz : z 0 = 0)
    (hs : 0 ∉ S) (ni : i ≠ 0) (mi : i ∉ S) (sep : Apart η z (insert 0 (insert i S)))
    (nj : j ≠ 0) (d : Fin 2) :
    |delta (rootFirst U z j d) i S| ≤ δ * (4*W₂ z i j) := by
  by_cases ne : i = j
  · subst j
    rw [change_at,rootFirst_off _ _ ni mi,sub_zero]
    exact (rootFirst_bound h hd hz (by simp [ni.symm,hs]) sep ni d).trans
      (mul_le_mul_of_nonneg_left (duplicate z i) hd)
  exact (new_first h hd hz hs ni mi sep nj ne d).trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (anchored_nn _) (by norm_num)) hd)

lemma second_change (h : PlaneNorm η U δ) (hd : 0 ≤ δ) (hz : z 0 = 0)
    (hs : 0 ∉ S) (ni : i ≠ 0) (mi : i ∉ S) (sep : Apart η z (insert 0 (insert i S)))
    (nj : j ≠ 0) (nk : k ≠ 0) (d b : Fin 2) :
    |delta (rootSecond U z j d k b) i S| ≤ δ * (27*W₃ z i j k) := by
  by_cases same : i = j ∨ i = k
  · have miss : j ∉ S ∨ k ∉ S := by
      rcases same with rfl|rfl
      · exact .inl mi
      exact .inr mi
    rw [change_at,rootSecond_off _ _ nj nk miss,sub_zero]
    exact (rootSecond_bound h hd hz (by simp [ni.symm,hs]) sep nj nk d b).trans
      (mul_le_mul_of_nonneg_left (repeat_first z i j k same) hd)
  push Not at same
  exact (new_second h hd hz hs ni mi sep nj nk same.1 same.2 d b).trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (anchored_nn _) (by norm_num)) hd)

end Orient.Vib
