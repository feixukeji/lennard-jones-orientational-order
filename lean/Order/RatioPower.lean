import Order.MotionPressure

noncomputable section
open LJ Real Filter Topology
namespace Orient.Vib.Mod

lemma ratio_power {g : ℝ → ℝ} (sm : ContDiffOn ℝ 2 g (Set.Ioi 0)) :
    ∃ K ≥ (1:ℝ), |g 1| ≤ K ∧ ∀ ξ : ℂ,
      ∃ d e, Line (fun t : ℝ => g ‖1+t • ξ‖) d e ∧
        |d| ≤ K*‖ξ‖ ∧ |e| ≤ K*‖ξ‖^2 := by
  let G (z : ℂ) := g ‖z‖
  have hn : ContDiffAt ℝ 2 (fun z : ℂ => ‖z‖) 1 := contDiffAt_id.norm ℝ one_ne_zero
  have hg : ContDiffAt ℝ 2 g ‖(1:ℂ)‖ := sm.contDiffAt (isOpen_Ioi.mem_nhds (by simp))
  have reg : ContDiffAt ℝ 2 G 1 := hg.comp 1 hn
  let K := max (max 1 |g 1|) (max ‖fderiv ℝ G 1‖ ‖D₂ G 1‖)
  have val : max 1 |g 1| ≤ K := le_max_left ..
  have bound : max ‖fderiv ℝ G 1‖ ‖D₂ G 1‖ ≤ K := le_max_right ..
  refine ⟨K,(le_max_left _ _).trans val,(le_max_right _ _).trans val,
    fun ξ => ⟨_,_,Line.along reg ξ,?_,?_⟩⟩
  · exact ((fderiv ℝ G 1).le_opNorm ξ).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans bound) (norm_nonneg _))
  refine (bilinear_bound (D₂ G 1) ξ ξ).trans ?_
  rw [mul_assoc,← pow_two]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans bound) (sq_nonneg _)

end Orient.Vib.Mod
