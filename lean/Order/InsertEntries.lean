import Order.RootEntries

noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Vib
open Concrete

variable {U : Correction} {η δ : ℝ} {z : Patch} {i j k : Lattice} {S : Finset Lattice}

private lemma delta_insert (f : Finset Lattice → ℝ) (i : Lattice) (S : Finset Lattice) :
    delta f i S = f (insert i S) - f S := by unfold delta; congr! 5

theorem insert_one (h : PlaneNorm η U δ) (hz : z 0 = 0)
    (hs : 0 ∉ S) (ni : i ≠ 0) (mi : i ∉ S) (sep : Apart η z (insert 0 (insert i S))) :
    |delta (rootDiff U z) i S| ≤ δ*W₁ z i := by
  let o : Fin 2 → Mark := ![(0, none), (i, none)]
  have w := patch_bound h sep o (by decide) (by decide)
    (by intro a; fin_cases a <;> simp [o])
    (by intro a b; fin_cases a <;> fin_cases b <;> simp [o, ni, ni.symm])
  have e : (fun a => z (o a).1) = Fin.cons (0 : Plane) ![z i] := by
    funext a; fin_cases a <;> first | exact hz | rfl
  rw [e, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero] at w
  change |applyMarks [(0, none), (i, none)] (listed U) z (insert 0 (insert i S))| ≤ δ*W₁ z i at w
  have h₀ : (0 : Lattice) ∉ insert i S := by simp [ni.symm, hs]
  refine (congrArg abs ?_).trans_le w
  simp only [delta_insert, rootDiff_eq hz, applyMarks, erase_insert h₀,
    erase_insert_of_ne ni.symm, erase_insert mi]
  ring

theorem insert_two (h : PlaneNorm η U δ) (hz : z 0 = 0)
    (hs : 0 ∉ S) (ni : i ≠ 0) (nj : j ≠ 0) (ne : i ≠ j)
    (mi : i ∉ S) (mj : j ∉ S) (sep : Apart η z (insert 0 (insert i (insert j S)))) :
    |delta (delta (rootDiff U z) i) j S| ≤ δ*W₂ z i j := by
  let o : Fin 3 → Mark := ![(0, none), (i, none), (j, none)]
  have w := patch_bound h sep o (by decide) (by decide)
    (by intro a; fin_cases a <;> simp [o])
    (by intro a b; fin_cases a <;> fin_cases b <;> simp [o, ni, ni.symm, nj, nj.symm, ne, ne.symm])
  have e : (fun a => z (o a).1) = Fin.cons (0 : Plane) ![z i, z j] := by
    funext a; fin_cases a <;> first | exact hz | rfl
  rw [e, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero] at w
  change |applyMarks [(0, none), (i, none), (j, none)] (listed U) z
    (insert 0 (insert i (insert j S)))| ≤ δ*W₂ z i j at w
  have h₀ : (0 : Lattice) ∉ insert i (insert j S) := by simp [ni.symm, nj.symm, hs]
  have hi : i ∉ insert j S := by simp [ne, mi]
  refine (congrArg abs ?_).trans_le w
  simp only [delta_insert, rootDiff_eq hz, applyMarks, erase_insert h₀, erase_insert hi,
    erase_insert mj, erase_insert_of_ne ni.symm, erase_insert_of_ne nj.symm, erase_insert_of_ne ne]
  ring

theorem insert_three (h : PlaneNorm η U δ) (hz : z 0 = 0)
    (hs : 0 ∉ S) (ni : i ≠ 0) (nj : j ≠ 0) (nk : k ≠ 0)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (mi : i ∉ S) (mj : j ∉ S) (mk : k ∉ S)
    (sep : Apart η z (insert 0 (insert i (insert j (insert k S))))) :
    |delta (delta (delta (rootDiff U z) i) j) k S| ≤ δ*W₃ z i j k := by
  let o : Fin 4 → Mark := ![(0, none), (i, none), (j, none), (k, none)]
  have w := patch_bound h sep o (by decide) (by decide)
    (by intro a; fin_cases a <;> simp [o])
    (by
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [o, ni, ni.symm, nj, nj.symm, nk, nk.symm, ij, ij.symm, ik, ik.symm, jk, jk.symm])
  have e : (fun a => z (o a).1) = Fin.cons (0 : Plane) ![z i, z j, z k] := by
    funext a; fin_cases a <;> first | exact hz | rfl
  rw [e, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero] at w
  change |applyMarks [(0, none), (i, none), (j, none), (k, none)] (listed U) z
    (insert 0 (insert i (insert j (insert k S))))| ≤ δ*W₃ z i j k at w
  have h₀ : (0 : Lattice) ∉ insert i (insert j (insert k S)) := by
    simp [ni.symm, nj.symm, nk.symm, hs]
  have hi : i ∉ insert j (insert k S) := by simp [ij, ik, mi]
  have hj : j ∉ insert k S := by simp [jk, mj]
  refine (congrArg abs ?_).trans_le w
  simp only [delta_insert, rootDiff_eq hz, applyMarks, erase_insert h₀, erase_insert hi,
    erase_insert hj, erase_insert mk, erase_insert_of_ne ni.symm, erase_insert_of_ne nj.symm,
    erase_insert_of_ne nk.symm, erase_insert_of_ne ij, erase_insert_of_ne ik, erase_insert_of_ne jk]
  ring

end Orient.Vib
