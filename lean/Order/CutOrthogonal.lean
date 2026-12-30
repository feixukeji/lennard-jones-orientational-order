import Order.LayerFields
import Order.TestWork

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete Cpl

variable {D : Finset Lattice} {ζ : Lattice → ℝ}

theorem test_cancel (pos : 0 < weightSum D ζ) (P : Patch) (g : Index D → ℝ)
    (v : Plane) :
    tested ζ (relativeField D ζ P) (fun i => g i - v (slot D i).2) =
      tested ζ (relativeField D ζ P) g := by
  have coord_zero (j : Fin 2) : ∑ w ∈ D, ζ w^2 * relativeField D ζ P w j = 0 := by
    have h := congrArg (EuclideanSpace.proj j : Plane →L[ℝ] ℝ) (zero_total pos P)
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h
    exact h
  have cancel : ∑ i : Index D, cutoff D ζ i ^ 2 *
      (components D (relativeField D ζ P) i * v (slot D i).2) = 0 := by
    let F (a : Fin D.card × Fin 2) :=
      ζ (point D a.1)^2 * (relativeField D ζ P (point D a.1) a.2 * v a.2)
    change (∑ i : Fin (D.card*2), F (finProdFinEquiv.symm i)) = 0
    rw [Equiv.sum_comp, Fintype.sum_prod_type, sum_comm]
    refine sum_eq_zero fun j _ => ?_
    simp only [F, ← mul_assoc, ← sum_mul]
    rw [sum_point D (fun w => ζ w^2 * relativeField D ζ P w j), coord_zero, zero_mul]
  simp only [tested, mul_sub, sum_sub_distrib, cancel, sub_zero]

theorem test_mass (pos : 0 < weightSum D ζ) (P : Patch) (r m : ℝ) :
    let T := testPatch D r m ζ P
    tested ζ T (components D P) = normSq (cutoff D ζ * components D T) := by
  have square (Q : Patch) :
      tested ζ Q (components D Q) = normSq (cutoff D ζ * components D Q) := by
    simp only [tested, normSq, Pi.mul_apply, mul_pow, ← pow_two]
  dsimp only [testPatch]
  split
  · exact square P
  rw [← test_cancel pos P (components D P) (cutMean D ζ P)]
  exact square (relativeField D ζ P)

end Orient.Vib.Block
