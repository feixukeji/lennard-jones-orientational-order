import Order.SquareTrace
import Order.CollarBounds

/-! Tests at small mass. Subtract the average with weights ζ²,
so the tested force can still be evaluated on the original coordinates. -/
noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete Cpl

variable {S D : Finset Lattice} {ζ : Lattice → ℝ} {P : Patch}

def weightSum (D : Finset Lattice) (ζ : Lattice → ℝ) := ∑ v ∈ D, ζ v^2

def cutMean (D : Finset Lattice) (ζ : Lattice → ℝ) (P : Patch) :=
  (weightSum D ζ)⁻¹ • ∑ v ∈ D, ζ v^2 • P v

def relativeField (D : Finset Lattice) (ζ : Lattice → ℝ) (P : Patch) : Patch :=
  fun v => P v - cutMean D ζ P

lemma weight_floor (sub : S ⊆ D) (one : ∀ v ∈ S, ζ v = 1) :
    (S.card:ℝ) ≤ weightSum D ζ := by
  have price : ∑ v ∈ S, ζ v^2 = S.card := by
    rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun v hv => by rw [one _ hv,one_pow]),
      sum_const,nsmul_eq_mul,mul_one]
  exact price.symm.trans_le (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _))

lemma zero_total (pos : 0 < weightSum D ζ) (P : Patch) :
    ∑ v ∈ D, ζ v^2 • relativeField D ζ P v = 0 := by
  simp only [relativeField,smul_sub,sum_sub_distrib,← sum_smul]
  rw [cutMean,← weightSum,smul_inv_smul₀ pos.ne',sub_self]

lemma center_gradient (D : Finset Lattice) (ζ : Lattice → ℝ) (P : Patch)
    (S : Finset Lattice) :
    Swap.Str.gradient S (relativeField D ζ P) = Swap.Str.gradient S P := by
  simp only [Swap.Str.gradient,relativeField,sub_sub_sub_cancel_right]

lemma mean_shift (D : Finset Lattice) (ne : D.Nonempty) (P : Patch) (a : Plane) :
    Concrete.mean D (fun v => P v - a) = Concrete.mean D P - a := by
  have nz := (Nat.cast_pos.mpr (card_pos.mpr ne) : (0:ℝ) < D.card).ne'
  rw [Concrete.mean,sum_sub_distrib,sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_sub,
    inv_smul_smul₀ nz,Concrete.mean]

lemma cut_shift (pos : 0 < weightSum D ζ) (P : Patch) (a : Plane) :
    cutMean D ζ (fun v => P v - a) = cutMean D ζ P - a := by
  simp only [cutMean,smul_sub,sum_sub_distrib,← sum_smul]
  rw [← weightSum,inv_smul_smul₀ pos.ne']

end Orient.Vib.Block
