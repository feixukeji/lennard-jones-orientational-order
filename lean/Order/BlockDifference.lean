import Order.BlockOscillation

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Block
open Concrete

theorem point_difference (p : ℕ) (P : Patch) {v w : Lattice}
    (hv : v ∈ square (2^p)) (hw : w ∈ square (2^p)) :
    ‖P v-P w‖^2 ≤ 4096*((p:ℝ)+1)^2*Swap.Str.gradient (square (2^p)) P := by
  let G := Swap.Str.gradient (square (2^p)) P
  have hg : 0 ≤ G := sum_nonneg fun _ _ => sq_nonneg _
  have chain (i) (hi : i ∈ square (2^p)) (j : ℕ) (hj : j ≤ p) :
      ‖P i - proj (2^j) P i‖ ≤ 32*(j:ℝ)*√G := by
    induction j with
    | zero => simp [one]
    | succ j ih =>
      have step : ‖proj (2^j) P i - proj (2^(j+1)) P i‖ ≤ 32*√G := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow, Real.sq_sqrt hg, show (32:ℝ)^2 = 1024 by norm_num]
        exact (pixel_bound (by positivity) (by positivity) (pow_dvd_pow 2 j.le_succ)
          (pow_dvd_pow 2 hj) (by rw [pow_succ]; omega) P hi).1
      refine (norm_sub_le_norm_sub_add_norm_sub _ (proj (2^j) P i) _).trans
        ((add_le_add (ih (by omega)) step).trans_eq ?_)
      rw [Nat.cast_succ]
      ring
  have close (i) (hi : i ∈ square (2^p)) :
      ‖P i - Concrete.mean (square (2^p)) P‖ ≤ 32*(p:ℝ)*√G := by
    have h := chain i hi p le_rfl
    rwa [proj, full (by positivity) hi] at h
  have bound : ‖P v-P w‖ ≤ 64*((p:ℝ)+1)*√G := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Concrete.mean (square (2^p)) P) _).trans ?_
    rw [norm_sub_rev _ (P w)]
    linarith only [close v hv, close w hw, Real.sqrt_nonneg G]
  refine (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hg]
  unfold G
  ring

end Orient.Vib.Block
