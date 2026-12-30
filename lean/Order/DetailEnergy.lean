import Order.MassLength
import Order.TraceResolution

noncomputable section
open LJ Real Finset MeasureTheory
namespace Orient.Vib.Block
open Concrete Cpl FinVol

variable {M N d e j : ℕ}

lemma gradient_le_total (S : Finset Lattice) (f : Lattice → Fin N)
    (U : Law d (N*2)) (V : Law e (N*2)) (z : Sample d e) {r m : ℝ} (h : 0 < r) :
    Swap.Str.gradient S (field f (gap U V z)) ≤ (region S f).total U V r m z := by
  rw [Box.total]
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right
    (mul_nonneg (weight_pos h m).le (by unfold Cpl.energy; positivity)))
  rw [Swap.Str.gradient, ← sum_point, Cpl.energy, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
    chart_edge_eval, ← gap_eval, LinearMap.map_sub, field_apply]

lemma detail_energy (hm : 16 ≤ M) {m B : ℝ} (small : m*M < 1)
    (hb : 65536 ≤ B) (f : Lattice → Fin N) (P : Law d (N*2)) (Q : Law e (N*2))
    (hj : j+1 ≤ rootLevel M) (z : Sample d e) :
    Cpl.energy P Q (levels M f (j+1)).dir z ≤
      B * FinVol.cost (2^(j+1)) (Cpl.factor M m) *
        (region (square (patchSize M)) f).total P Q M m z := by
  let S := square (patchSize M)
  let X := field f (gap P Q z)
  have hp : 0 < (M:ℝ) := Nat.cast_pos.mpr (by omega)
  have hn : 0 < (patchSize M:ℝ) := Nat.cast_pos.mpr (size_pos M)
  have hg : 0 ≤ Swap.Str.gradient S X := sum_nonneg fun _ _ => sq_nonneg _
  have ge := gradient_le_total S f P Q z (m := m) hp
  have cost : FinVol.cost (2^(j+1)) (Cpl.factor M m) = 1/((2:ℝ)^(j+1))^8 := by
    rw [FinVol.cost, Cpl.factor, max_eq_left small.le, Real.sqrt_one, one_pow, min_eq_left]
    exact one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (one_le_pow₀ (by norm_num)))
  have eq := ((scale_bounds hm).2.2 j (by omega)).2
  have ratio : 4*(blockSize M j:ℝ)^2 * ((2:ℝ)^(j+1))^8 = 1024*(patchSize M:ℝ)^2 := by
    rw [← eq, pow_succ]
    ring
  simp only [Cpl.energy, ← gap_eval, level_mass]
  rw [cost, mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right (part_gradient hj X) (by positivity)).trans ?_
  rw [mul_right_comm, ratio, mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (by linarith only [hb]) ge hg (by linarith only [hb])) (sq_nonneg _)

end Orient.Vib.Block
