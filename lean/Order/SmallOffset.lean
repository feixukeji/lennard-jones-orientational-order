import Order.PhiLine

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Mod
open Concrete

lemma small_offset {η l D t : ℝ} {V : Finset Lattice} {v : Patch}
    (he : 0 < η) (gap : 2*η < l) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hD : D ≤ η/4) (hv : v 0 = 0) (hd : 0 ≤ D) (bound : ∀ i ∈ V, ‖v i‖ ≤ D) :
    Apart η (triPoint l + t • v) (insert 0 V) := by
  have shift (i : Lattice) (hi : i ∈ insert 0 V) : ‖t • v i‖ ≤ D := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans ?_
    rcases mem_insert.mp hi with rfl | m
    · rwa [hv, norm_zero]
    exact bound i m
  intro i hi j hj ne
  have sep := tri_apart gap (insert 0 V) i hi j hj ne
  have err := (norm_sub_le _ _).trans (add_le_add (shift i hi) (shift j hj))
  have lower := norm_sub_le ((triPoint l i - triPoint l j) + (t • v i - t • v j))
    (t • v i - t • v j)
  rw [add_sub_cancel_right] at lower
  simp only [Pi.add_apply, Pi.smul_apply, add_sub_add_comm]
  linarith only [sep, err, lower, he, hD]

lemma coarse_offset {η D B x y d : ℝ} (he : 0 < η) (hb : 0 ≤ B)
    (big : η/4 < D) (hx : |x| ≤ B) (hy : |y| ≤ B) (hd : |d| ≤ B*D) :
    |x-y-d| ≤ (1+2*(4/η)^2+4/η)*B*D^2 := by
  have dp : 0 < D := lt_trans (by positivity) big
  have scale : 1 ≤ 4/η * D := by
    rw [div_mul_eq_mul_div, le_div_iff₀ he]
    linarith only [big]
  have constant := mul_le_mul_of_nonneg_left (one_le_pow₀ scale (n := 2)) hb
  have linear := mul_le_mul_of_nonneg_left scale (mul_nonneg hb dp.le)
  linarith only [abs_sub (x-y) d, abs_sub x y, hx, hy, hd, constant, linear,
    mul_nonneg hb (sq_nonneg D)]

end Orient.Vib.Mod
