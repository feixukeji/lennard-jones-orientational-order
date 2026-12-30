import Order.TerminalForms
import Order.DetailShift
import Order.DetailBudget

/-! Two choices of the constant component of a layer. -/
noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete Cpl

variable {N M a : ℕ}

def chooseRead (D : Finset Lattice) (r m : ℝ) (ζ : Lattice → ℝ)
    (f : Lattice → Fin N) (L : Read N) :=
  if 1 ≤ m*r then L else subRead D ζ f L

def testAxis (D : Finset Lattice) (r m : ℝ) (ζ : Lattice → ℝ)
    (f : Lattice → Fin N) (i : Fin (D.card*2)) :=
  if 1 ≤ m*r then coord D f i else coord D f i - cutAxis D ζ f (slot D i).2

def testSlice (M a : ℕ) (m : ℝ) (ζ : Lattice → ℝ) (f : Lattice → Fin N)
    (j : ℕ) (i : Fin ((enlarged (patchSize M) a).card*2)) :=
  if 1 ≤ m*M then sliceDir M a f j i else adjusted M a ζ f j i

def testPatch (D : Finset Lattice) (r m : ℝ) (ζ : Lattice → ℝ) (P : Patch) :=
  if 1 ≤ m*r then P else relativeField D ζ P

lemma read_choice (D : Finset Lattice) (r m : ℝ) (ζ : Lattice → ℝ)
    (f : Lattice → Fin N) (L : Read N) :
    field f (chooseRead D r m ζ f L) = testPatch D r m ζ (field f L) := by
  unfold chooseRead testPatch
  split
  · rfl
  exact subRead_field ..

lemma read_axis (D : Finset Lattice) (r m : ℝ) (ζ : Lattice → ℝ)
    (f : Lattice → Fin N) (L : Read N) (i : Fin (D.card*2)) :
    L (testAxis D r m ζ f i) =
      testPatch D r m ζ (field f L) (slot D i).1 (slot D i).2 := by
  rw [← read_choice,field_apply,testAxis,chooseRead]
  split
  · rfl
  rw [map_sub,subRead_axis]
  rfl

lemma read_slice (m : ℝ) (ζ : Lattice → ℝ) (f : Lattice → Fin N) (L : Read N)
    (j : ℕ) (i : Fin ((enlarged (patchSize M) a).card*2)) :
    let D := enlarged (patchSize M) a
    L (testSlice M a m ζ f j i) = chooseRead D M m ζ f L (sliceDir M a f j i) := by
  intro D
  rw [testSlice,chooseRead]
  split
  · rfl
  exact adjusted_eval ζ f L j i

lemma expand_slices (m : ℝ) (ζ : Lattice → ℝ) (f : Lattice → Fin N)
    (i : Fin ((enlarged (patchSize M) a).card*2)) :
    let D := enlarged (patchSize M) a
    testAxis D M m ζ f i = ∑ j ∈ range (rootLevel M+1), testSlice M a m ζ f j i := by
  intro D
  by_cases h : 1 ≤ m*M
  · simp only [testAxis,testSlice,ite_eq_left h]
    exact expand_coord f i
  simp only [testAxis,testSlice,ite_eq_right h]
  exact expand_adjusted ζ f i

end Orient.Vib.Block
