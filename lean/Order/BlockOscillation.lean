import Order.BlockGrid

noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete Swap.Str

private lemma cell_scatter {s : ℕ} (hs : 0 < s) (P : Patch) (v : Lattice) :
    (∑ w ∈ cell s v, ‖P w - proj s P v‖^2) ≤ 4*(s:ℝ)^2*gradient (cell s v) P := by
  have interval (i : ℤ) : Swap.Str.Interval (side s i) := by
    intro a ha b hb k lo hi
    exact mem_Ico.mpr ⟨(mem_Ico.mp ha).1.trans lo, hi.trans_lt (mem_Ico.mp hb).2⟩
  have pos : 0 < ((cell s v).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨v, own hs v⟩)
  have bound := le_of_mul_le_mul_left ((scatter (cell s v) P).trans
    (path_sum (interval v.1) (interval v.2) P)) pos
  rw [side_card, side_card] at bound
  exact bound.trans_eq (by unfold cell; ring)

private lemma proj_square {s : ℕ} (P : Patch) (v : Lattice) {D : Finset Lattice}
    (sub : cell s v ⊆ D) : (s:ℝ)^2 * ‖proj s P v‖^2 ≤ mass₂ D P := by
  have h := mean_square (cell s v) P
  rw [cell_card, Nat.cast_pow] at h
  exact h.trans (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _)

theorem pixel_bound {n s t : ℕ} (hs : 0 < s) (ht : 0 < t) (div : s ∣ t) (big : t ∣ n)
    (ratio : t ≤ 16*s) (P : Patch) {v : Lattice} (m : v ∈ square n) :
    ‖proj s P v-proj t P v‖^2 ≤ 1024*gradient (square n) P ∧
    (s:ℝ)^2 * ‖proj s P v-proj t P v‖^2 ≤ 4*mass₂ (square n) P := by
  have nested := cell_nested hs div ht v
  have sub := inside ht big m
  constructor
  · have center (c : Plane) : proj s (fun w => P w - c) v = proj s P v - c := by
      have nz : ((cell s v).card : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (card_pos.mpr ⟨v, own hs v⟩)).ne'
      simp only [proj, Concrete.mean, sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_sub, inv_smul_smul₀ nz]
    have avg := proj_square (fun w => P w - proj t P v) v nested
    rw [center] at avg
    have size : (t : ℝ) ≤ 16*s := by exact_mod_cast ratio
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (s:ℝ)^2)
    refine (avg.trans (cell_scatter ht P v)).trans ?_
    calc
      _ ≤ 4 * (16*(s:ℝ))^2 * gradient (square n) P :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) size 2)
          (by norm_num)) (gradient_mono sub P) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by ring
  · have small := proj_square P v (nested.trans sub)
    have st : (s:ℝ)^2 ≤ (t:ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.le_of_dvd ht div)) _
    have large := (mul_le_mul_of_nonneg_right st (sq_nonneg ‖proj t P v‖)).trans
      (proj_square P v sub)
    have tri := tri_sq (proj s P v) 0 (proj t P v)
    rw [sub_zero, zero_sub, norm_neg] at tri
    linarith only [small, large, mul_le_mul_of_nonneg_left tri (sq_nonneg (s:ℝ))]

theorem total_bound {n s : ℕ} (hs : 0 < s) (div : s ∣ n) (P : Patch) :
    mass₂ (square n) (P-proj s P) ≤ 4*(s:ℝ)^2*gradient (square n) P := by
  have part := partition hs div
  unfold mass₂
  rw [← part.sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (part.gradient P) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun D hD => ?_
  obtain ⟨v, _, rfl⟩ := mem_image.mp hD
  refine le_trans (le_of_eq ?_) (cell_scatter hs P v)
  refine sum_congr rfl fun w hw => ?_
  rw [Pi.sub_apply, on_cell hs P hw]

end Orient.Vib.Block
