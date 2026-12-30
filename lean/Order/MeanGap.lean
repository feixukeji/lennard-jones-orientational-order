import Order.SquareDomain

/-! Controls for averages over a subset of a square. The subset may be
rotated relative to the square and need not be a rectangle. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete

lemma mean_minus (P : Patch) (d : Plane) {D : Finset Lattice} (ne : D.Nonempty) :
    mean D (fun x => P x-d) = mean D P - d := by
  have nz := (Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr ne)).ne'
  rw [mean,sum_sub_distrib,smul_sub,sum_const,← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ nz,mean]

lemma mean_cost {D S : Finset Lattice} (h : D ⊆ S) (ne : D.Nonempty)
    (P : Patch) (d : Plane) :
    D.card * ‖mean D P - d‖^2 ≤ ∑ x ∈ S, ‖P x-d‖^2 := by
  rw [← mean_minus P d ne]
  exact (Swap.Str.mean_square _ _).trans
    (sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _)

lemma mean_gap {D : Finset Lattice} {n : ℕ} {P : Patch} {d : Plane} {e : ℝ}
    (hn : 0 < n) (he : 0 ≤ e)
    (big : n^2 ≤ 16*D.card) {S : Finset Lattice} (sub : D ⊆ S)
    (cost : ∑ x ∈ S, ‖P x-d‖^2 ≤ 36*(n:ℝ)^2*e^2) :
    ‖mean D P-d‖ ≤ 24*e := by
  have pos : 0 < D.card := by
    have : 0 < n^2 := by positivity
    omega
  have size : (n:ℝ)^2 ≤ 16*D.card := by exact_mod_cast big
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr pos : 0 < (D.card:ℝ))
  refine ((mean_cost sub (card_pos.mp pos) P d).trans cost).trans ?_
  linarith only [mul_le_mul_of_nonneg_right size (sq_nonneg e)]

lemma grid_energy_nn (P : Patch) (v : Lattice) (n : ℕ) : 0 ≤ gridEnergy P v n := by
  rw [grid_sum]
  exact sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma mean_grid_add (P : Patch) (v : Lattice) (n : ℕ) :
    mean (gridBox v n) P = mean (Concrete.box n) (fun x => P (v+x)) := by
  rw [mean,mean,← grid_image,card_image_of_injective _ (add_right_injective v),
    sum_image (add_right_injective v).injOn]

lemma grid_ne (v : Lattice) (n : ℕ) : (gridBox v n).Nonempty :=
  card_pos.mp (by rw [grid_card]; positivity)

lemma grid_large {n m : ℕ} (v : Lattice) (d : n ≤ 2*m+1) :
    n^2 ≤ 16*(gridBox v m).card := by
  rw [grid_card]
  exact (Nat.pow_le_pow_left d 2).trans (Nat.le_mul_of_pos_left _ (by decide))

end Orient.Rec
