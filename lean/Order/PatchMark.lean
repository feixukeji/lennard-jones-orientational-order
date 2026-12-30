import Order.MarkWeights
import Orient.Vib.Mod.Line

/-! Labelled coordinate differentiation and deletion on a finite patch.
The operation order agrees with `Orient.mixed`. -/
noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Vib
open Concrete

abbrev Mark := Lattice × Option (Fin 2)

def vary (z : Patch) (i : Lattice) (d : Fin 2) (t : ℝ) : Patch :=
  Function.update z i (z i + t • EuclideanSpace.single d 1)

def applyMarks : List Mark → (Patch → Finset Lattice → ℝ) → Patch → Finset Lattice → ℝ
  | [], f => f
  | (i,none)::l, f => fun z S => applyMarks l f z S - applyMarks l f z (S.erase i)
  | (i,some d)::l, f => fun z S => deriv (fun t => applyMarks l f (vary z i d t) S) 0

def firstAt (U : Correction) (z : Patch) (S : Finset Lattice) (i : Lattice) (d : Fin 2) :=
  applyMarks [(i,some d)] (listed U) z S

def secondAt (U : Correction) (z : Patch) (S : Finset Lattice)
    (i : Lattice) (d : Fin 2) (j : Lattice) (b : Fin 2) :=
  applyMarks [(i,some d),(j,some b)] (listed U) z S

lemma firstAt_off (U : Correction) (z : Patch) (S : Finset Lattice) (i : Lattice) (d : Fin 2)
    (h : i ∉ S) : firstAt U z S i d = 0 := by
  have eq (t) : listed U (vary z i d t) S = listed U z S := by
    unfold listed
    refine congrArg _ (image_congr fun a ha => ?_)
    rw [vary,Function.update_of_ne (ne_of_mem_of_not_mem ha h)]
  simp only [firstAt,applyMarks,eq,deriv_const']

lemma secondAt_off (U : Correction) (z : Patch) (S : Finset Lattice)
    (i : Lattice) (d : Fin 2) (j : Lattice) (b : Fin 2) (h : i ∉ S ∨ j ∉ S) :
    secondAt U z S i d j b = 0 := by
  change deriv (fun t => firstAt U (vary z i d t) S j b) 0 = _
  rcases h with h|h
  · have eq (t) : firstAt U (vary z i d t) S j b = firstAt U z S j b := by
      by_cases hj : j ∈ S
      swap
      · rw [firstAt_off _ _ _ _ _ hj,firstAt_off _ _ _ _ _ hj]
      unfold firstAt
      simp only [applyMarks]
      congr 1
      funext u
      unfold listed
      refine congrArg _ (image_congr fun a ha => ?_)
      by_cases e : a = j
      · simp [e,vary,Function.update_of_ne (ne_of_mem_of_not_mem hj h)]
      simp [vary,Function.update_of_ne e,Function.update_of_ne (ne_of_mem_of_not_mem ha h)]
    simp only [eq,deriv_const']
  simp only [firstAt_off _ _ _ _ _ h,deriv_const']

end Orient.Vib
