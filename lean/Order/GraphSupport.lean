import Order.ListMoments

noncomputable section
open LJ Real Finset MeasureTheory
open scoped RealInnerProductSpace
namespace Orient.Vib.MassPath

variable {n : ℕ} {K : Vec (n*2) → ℝ} {t : ℝ}

theorem gaussian_tangent (p : MassPath K) (hk : ContDiff ℝ 2 K)
    (zero : K 0 = 0) (pos : ∀ x v, 0 ≤ Mod.D₂ K x v v) (ht : 0 < t) :
    p.logZ t ≤ n*log (π/t) := by
  let z := (InnerProductSpace.toDual ℝ (Vec (n*2))).symm (fderiv ℝ K 0)
  have compare : p.logZ t ≤ log (integralZ (shifted (massive K t) z)) := by
    simpa only [logZ, energy, sub_self, zero_mul, sub_nonpos] using
      support_at (p.smooth t ht) (p.smooth t ht) (p.center t ht) z
  have tangent (x : Vec (n*2)) : ⟪z,x⟫ ≤ K x := by
    simpa only [z, InnerProductSpace.toDual_symm_apply, zero, zero_add, zero_div, add_zero]
      using Mod.support_lower hk 0 x (fun y => pos y x)
  have smooth := shifted_smooth (p.smooth t ht) z
  have h := integral_mono (exp_int smooth) (gaussian_int ht) (by
    intro x
    dsimp only [shifted, massive]
    rw [exp_le_exp]
    linarith only [tangent x])
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ht] at h
  refine compare.trans ((log_le_log (integralZ_pos smooth) h).trans_eq ?_)
  rw [log_rpow (by positivity), finrank_euclideanSpace_fin, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem normalizer_eq : normalizer = π := by
  simpa [normalizer] using
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Plane) zero_lt_one

end Orient.Vib.MassPath
