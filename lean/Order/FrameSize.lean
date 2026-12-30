import Order.Frame

noncomputable section
open LJ hiding box
open LJ.Local Real Finset
namespace Orient.Vib.Block
open Concrete FinVol

theorem offset_distance (v : Lattice) : distance 0 v ≤ 2*‖pt v‖ := by
  have cast (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have coord : distance 0 v ≤ (hd v : ℝ) := by
    simp only [distance, Prod.fst_zero, Prod.snd_zero, Int.cast_zero, zero_sub, abs_neg, cast]
    rw [← Nat.cast_max]
    exact Nat.cast_le.mpr (by unfold hd; omega)
  have h := hd_le_norm_ev v
  unfold ev at h
  rw [triPoint_smul, norm_smul, Real.norm_of_nonneg aLJ_pos.le] at h
  have geom : √3 / 2 * hd v ≤ ‖pt v‖ := by
    apply le_of_mul_le_mul_left _ aLJ_pos
    linarith only [h]
  have root : 1 ≤ √3 := Real.one_le_sqrt.mpr (by norm_num)
  linarith only [coord, geom, mul_le_mul_of_nonneg_right root (Nat.cast_nonneg (α := ℝ) (hd v))]

theorem box_distance {k : ℕ} {v : Lattice} (hv : v ∈ box (4*2^k)) :
    distance 0 v ≤ 4*(2:ℝ)^k := by
  simp only [Concrete.box, mem_product, mem_Icc] at hv
  simp only [distance, Prod.fst_zero, Prod.snd_zero, Int.cast_zero, zero_sub, abs_neg,
    max_le_iff, abs_le]
  exact_mod_cast hv

theorem list_distance {B : ℝ} (hb : 0 ≤ B) {k : ℕ} {v : Lattice}
    (hv : v ∈ Mod.listSites B k) : distance 0 v ≤ 2*B*(2:ℝ)^k := by
  rcases mem_insert.mp hv with rfl | h
  · simp only [distance, sub_self, abs_zero, max_self]
    positivity
  rw [mul_assoc]
  exact (offset_distance v).trans (mul_le_mul_of_nonneg_left ((offsets_iff _ _).mp h).2
    (by norm_num))

end Orient.Vib.Block
