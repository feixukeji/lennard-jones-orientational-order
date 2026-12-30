import Order.RootEntries

/-! Inserting a label different from all the differentiation labels.
The two differentiations may act at the same label. -/
noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Vib
open Concrete

variable {U : Correction} {η δ : ℝ} {z : Patch} {i j k : Lattice} {S : Finset Lattice}

lemma change_at (f : Finset Lattice → ℝ) (i : Lattice) (S : Finset Lattice) :
    delta f i S = f (insert i S) - f S := by unfold delta; congr! 5

lemma new_first (h : PlaneNorm η U δ) (hd : 0 ≤ δ) (hz : z 0 = 0)
    (hs : 0 ∉ S) (ni : i ≠ 0) (mi : i ∉ S) (sep : Apart η z (insert 0 (insert i S)))
    (nj : j ≠ 0) (ne : i ≠ j) (d : Fin 2) :
    |delta (rootFirst U z j d) i S| ≤ δ * W₂ z i j := by
  rw [change_at]
  by_cases mj : j ∈ S
  swap
  · rw [rootFirst_off _ _ nj (by simp [ne.symm,mj]),rootFirst_off _ _ nj mj,sub_self,abs_zero]
    exact mul_nonneg hd (anchored_nn _)
  let o : Fin 3 → Mark := ![(0,none),(i,none),(j,some d)]
  have w := patch_bound h sep o (by decide) (by decide)
    (by intro a; fin_cases a <;> simp [o,mj])
    (by intro a b; fin_cases a <;> fin_cases b <;> simp [o,ni,ni.symm,nj.symm,ne])
  have e : (fun a => z (o a).1) = Fin.cons (0 : Plane) ![z i,z j] := by
    funext a; fin_cases a <;> first | exact hz | rfl
  rw [e,List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero] at w
  change |(firstAt U z (insert 0 (insert i S)) j d -
      firstAt U z ((insert 0 (insert i S)).erase i) j d) -
      (firstAt U z ((insert 0 (insert i S)).erase 0) j d -
      firstAt U z (((insert 0 (insert i S)).erase 0).erase i) j d)| ≤ _ at w
  rw [erase_insert_of_ne ni.symm,erase_insert mi,erase_insert (by simp [ni.symm,hs]),
    erase_insert mi] at w
  unfold rootFirst
  convert w using 2
  ring
  rfl

lemma new_second (h : PlaneNorm η U δ) (hd : 0 ≤ δ) (hz : z 0 = 0)
    (hs : 0 ∉ S) (ni : i ≠ 0) (mi : i ∉ S) (sep : Apart η z (insert 0 (insert i S)))
    (nj : j ≠ 0) (nk : k ≠ 0) (ij : i ≠ j) (ik : i ≠ k) (d b : Fin 2) :
    |delta (rootSecond U z j d k b) i S| ≤ δ * W₃ z i j k := by
  rw [change_at]
  by_cases mem : j ∈ S ∧ k ∈ S
  swap
  · have miss := not_and_or.mp mem
    rw [rootSecond_off _ _ nj nk (by simpa [ij.symm,ik.symm] using miss),
      rootSecond_off _ _ nj nk miss,sub_self,abs_zero]
    exact mul_nonneg hd (anchored_nn _)
  let o : Fin 4 → Mark := ![(0,none),(i,none),(j,some d),(k,some b)]
  have w := patch_bound h sep o (by decide) (by decide)
    (by intro a; fin_cases a <;> simp [o,mem])
    (by intro a c; fin_cases a <;> fin_cases c <;> simp [o,ni,ni.symm,nj.symm,nk.symm,ij,ik])
  have e : (fun a => z (o a).1) = Fin.cons (0 : Plane) ![z i,z j,z k] := by
    funext a; fin_cases a <;> first | exact hz | rfl
  rw [e,List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero] at w
  let F (T) := secondAt U z T j d k b
  let T := insert 0 (insert i S)
  change |(F T-F (T.erase i))-(F (T.erase 0)-F ((T.erase 0).erase i))| ≤ _ at w
  unfold T at w
  rw [erase_insert_of_ne ni.symm,erase_insert mi,erase_insert (by simp [ni.symm,hs]),
    erase_insert mi] at w
  change |(F (insert 0 (insert i S))-F (insert i S))-(F (insert 0 S)-F S)| ≤ _
  convert w using 2
  ring
  rfl

lemma two_new_first (h : PlaneNorm η U δ) (hd : 0 ≤ δ) (hz : z 0 = 0)
    (hs : 0 ∉ S) (ni : i ≠ 0) (nj : j ≠ 0) (ne : i ≠ j)
    (mi : i ∉ S) (mj : j ∉ S) (sep : Apart η z (insert 0 (insert i (insert j S))))
    (nk : k ≠ 0) (ik : i ≠ k) (jk : j ≠ k) (d : Fin 2) :
    |delta (delta (rootFirst U z k d) i) j S| ≤ δ * W₃ z i j k := by
  simp only [change_at]
  by_cases mem : k ∈ S
  swap
  · simp only [rootFirst_off _ _ nk (show k ∉ insert i (insert j S) by simp [ik.symm,jk.symm,mem]),
      rootFirst_off _ _ nk (show k ∉ insert i S by simp [ik.symm,mem]),
      rootFirst_off _ _ nk (show k ∉ insert j S by simp [jk.symm,mem]),
      rootFirst_off _ _ nk mem,sub_self,abs_zero]
    exact mul_nonneg hd (anchored_nn _)
  let o : Fin 4 → Mark := ![(0,none),(i,none),(j,none),(k,some d)]
  have w := patch_bound h sep o (by decide) (by decide)
    (by intro a; fin_cases a <;> simp [o,mem])
    (by intro a c; fin_cases a <;> fin_cases c <;>
      simp [o,ni,ni.symm,nj,nj.symm,nk.symm,ne,ne.symm,ik,jk])
  have e : (fun a => z (o a).1) = Fin.cons (0 : Plane) ![z i,z j,z k] := by
    funext a; fin_cases a <;> first | exact hz | rfl
  rw [e,List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero] at w
  let F (T) := firstAt U z T k d
  let T := insert 0 (insert i (insert j S))
  let G (A : Finset Lattice) := F A-F (A.erase j)
  change |(G T-G (T.erase i))-(G (T.erase 0)-G ((T.erase 0).erase i))| ≤ _ at w
  unfold G T F at w
  simp only [erase_insert_of_ne ni.symm,erase_insert_of_ne nj.symm,erase_insert_of_ne ne,
    erase_insert mj,erase_insert (show i ∉ insert j S by simp [ne,mi]),
    erase_insert (show 0 ∉ insert i (insert j S) by simp [ni.symm,nj.symm,hs])] at w
  unfold rootFirst
  convert w using 2
  ring
  rfl

end Orient.Vib
