import Order.ChartPairs

noncomputable section
open LJ LJ.Low Real Set Metric
namespace Orient.Vib.Pinned

theorem spring_continuity (w : Window) {l R ε : ℝ} (hl : 0 < l) (hε : 0 < ε) :
    ∃ t > 0, ∀ z : Plane, l ≤ ‖z‖ → ‖z‖ ≤ R → ∀ z' : Plane, ‖z'-z‖ ≤ t →
      ∀ v : Plane, |spring z' v w.m w.n - spring z v w.m w.n| ≤ ε*‖v‖^2 := by
  let F (z : Plane) := Gen.V w.m w.n ‖z‖
  let S := closedBall (0 : Plane) (R+1) ∩ {z | l/2 ≤ ‖z‖}
  have compact : IsCompact S :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have smooth (z : Plane) (hz : z ∈ S) : ContDiffAt ℝ 2 F z := by
    have pos : 0 < ‖z‖ := (half_pos hl).trans_le hz.2
    have norm : ContDiffAt ℝ 2 (fun y : Plane => ‖y‖) z :=
      contDiffAt_id.norm ℝ (norm_pos_iff.mp pos)
    unfold F Gen.V
    exact ((contDiffAt_const.mul (norm.rpow_const_of_ne pos.ne')).sub
      (contDiffAt_const.mul (norm.rpow_const_of_ne pos.ne'))).div_const _
  have cont : ContinuousOn (Mod.D₂ F) S := fun z hz =>
    ((smooth z hz).fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv
      one_ne_zero |>.continuousWithinAt
  have uniform : UniformContinuousOn (Mod.D₂ F) S :=
    compact.uniformContinuousOn_of_continuous cont
  obtain ⟨δ, hδ, close⟩ := (Metric.uniformContinuousOn_iff (f := Mod.D₂ F)).mp uniform ε hε
  refine ⟨min (min (l/2) 1) (δ/2), by positivity, ?_⟩
  intro z lo hi z' ht v
  rw [le_min_iff, le_min_iff] at ht
  have hz : z ∈ S := ⟨mem_closedBall_zero_iff.mpr (by linarith), (half_lt_self hl).le.trans lo⟩
  have hz' : z' ∈ S := by
    obtain ⟨a, b⟩ := abs_le.mp (abs_norm_sub_norm_le z' z)
    exact ⟨mem_closedBall_zero_iff.mpr (by linarith only [b, ht.1.2, hi]),
      show l/2 ≤ ‖z'‖ by linarith only [a, ht.1.1, lo]⟩
  have small := close z' hz' z hz (by rw [dist_eq_norm]; exact ht.2.trans_lt (half_lt_self hδ))
  have op : ‖Mod.D₂ F z' - Mod.D₂ F z‖ < ε :=
    (dist_eq_norm (Mod.D₂ F z') (Mod.D₂ F z)).symm.trans_lt small
  have eval (y : Plane) (hy : y ∈ S) : spring y v w.m w.n = Mod.D₂ F y v v :=
    (Mod.Line.along (smooth y hy) v).second.deriv
  rw [eval z' hz', eval z hz]
  refine (Mod.bilinear_bound (Mod.D₂ F z' - Mod.D₂ F z) v v).trans ?_
  rw [mul_assoc, ← pow_two]
  exact mul_le_mul_of_nonneg_right op.le (sq_nonneg _)

end Orient.Vib.Pinned
