import Order.LayerFields

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete FinVol Cpl

variable {M a N : ℕ} {ζ : Lattice → ℝ}

theorem slice_point (hm : 16 ≤ M) (half : 2*a ≤ patchSize M)
    (one : ∀ v ∈ square (patchSize M), ζ v = 1) (unit : ∀ v, ζ v^2 ≤ 1)
    (f : Lattice → Fin N) (L : Read N) (m : ℝ)
    (j : ℕ) (hj : j < rootLevel M+1) (i : Fin ((enlarged (patchSize M) a).card*2)) :
    let D := enlarged (patchSize M) a
    let X := field f L
    (L (testSlice M a m ζ f j i))^2 ≤
      4096*Swap.Str.gradient D X + 262144*m^2*Swap.Str.mass₂ D X := by
  intro D X
  let u := slot D i
  let b := corner (patchSize M) a u.1
  let A := chooseRead D M m ζ f L
  let P := field (shifted f b) A
  have inside : u.1-b ∈ square (patchSize M) := covers_point half (slot_mem D i)
  have shift := shift_bound (n := patchSize M) f A (corner_mem (patchSize M) a u.1)
  have chosen : field f A = testPatch D M m ζ X := read_choice D M m ζ f L
  have gn : 0 ≤ Swap.Str.gradient D X := sum_nonneg fun _ _ => sq_nonneg _
  have mn : 0 ≤ Swap.Str.mass₂ D X := sum_nonneg fun _ _ => sq_nonneg _
  rw [read_slice]
  change (A (direction M (shifted f b) j (u.1-b) u.2))^2 ≤ _
  rw [read_direction,← sq_abs]
  refine (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (part M P j (u.1-b)) u.2)
    2).trans ?_
  obtain ⟨mass,grad⟩ := part_bounds (Nat.le_of_lt_succ hj) P inside
  by_cases zero : j = 0
  case neg =>
    have same : Swap.Str.gradient D (field f A) = Swap.Str.gradient D X := by
      rw [chosen,testPatch]
      split
      · rfl
      exact center_gradient ..
    refine (grad zero).trans (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
    exact mul_le_mul (by norm_num) (shift.2.trans_eq same)
      (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  subst j
  have pos : 0 < (patchSize M:ℝ) := Nat.cast_pos.mpr (size_pos M)
  rw [show blockSize M 0 = patchSize M by simp [blockSize,patchSize]] at mass
  apply le_of_mul_le_mul_left _ (pow_pos pos 2)
  refine mass.trans ((mul_le_mul_of_nonneg_left shift.1 (by norm_num)).trans ?_)
  rw [chosen,testPatch,mul_add]
  split
  next high =>
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have size : (M:ℝ) ≤ 256*patchSize M := by exact_mod_cast (scale_bounds hm).2.1
    have scale : 1 ≤ m^2*(256*(patchSize M:ℝ))^2 := by
      have h := pow_le_pow_left₀ zero_le_one high 2
      rw [one_pow,mul_pow] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) size 2) (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 4) scale) mn).trans_eq (by ring)
  next low =>
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    obtain ⟨wp,size⟩ := weights_ok half one
    have rel := relative_mass wp size unit X (Concrete.mean D X)
    have side : (patchSize M:ℝ)+2*a ≤ 2*patchSize M := by
      exact_mod_cast (show patchSize M+2*a ≤ 2*patchSize M by omega)
    have scatter : Swap.Str.mass₂ D (fun v => X v - Concrete.mean D X) ≤
        16*(patchSize M:ℝ)^2 * Swap.Str.gradient D X := by
      refine (collar_scatter (h := a) (size_pos M) X).trans (mul_le_mul_of_nonneg_right ?_ gn)
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) side 2)
        (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)
    have bound := rel.trans (mul_le_mul_of_nonneg_left scatter (by norm_num))
    refine (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    linarith only [mul_nonneg (sq_nonneg (patchSize M:ℝ)) gn]

end Orient.Vib.Block
