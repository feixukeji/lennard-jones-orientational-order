import Order.PowerInterpolation

noncomputable section
open LJ Real Set
namespace Orient.Vib.Mod
open Concrete FinVol

theorem power_coefficient (w : Window) (g : ℝ → ℝ) (sm : ContDiffOn ℝ 2 g (Ioi 0)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ interval w, 0 < x ∧ x⁻¹ ≤ B ∧ |g x| ≤ B ∧
      ∀ h : ℝ, ∃ d e, Line (fun t => g (x+t*h)) d e ∧ |d| ≤ B*|h| ∧ |e| ≤ B*h^2 := by
  let J := Icc (Exp.ell w.m w.n (right w+1)) (Exp.ell w.m w.n 1)
  have hr : 1 < right w := (end_spec w (u := w.hi+1) (by linarith [w.hi_ge,w.he])).1
  have lo : 0 < Exp.ell w.m w.n (right w+1) :=
    Exp.ell_pos (Concrete.hn w) w.hm (by linarith)
  have sub : J ⊆ Ioi (0:ℝ) := fun _ hx => lo.trans_le hx.1
  have d := sm.fderiv_of_isOpen (m := 1) isOpen_Ioi (by norm_num)
  have e := d.fderiv_of_isOpen (m := 0) isOpen_Ioi (by norm_num)
  let F := fun x : ℝ => x⁻¹ + |g x| + ‖fderiv ℝ g x‖ + ‖D₂ g x‖
  have inv : ContinuousOn (fun x : ℝ => x⁻¹) (Ioi 0) :=
    continuousOn_id.inv₀ fun _ hx => (mem_Ioi.mp hx).ne'
  have cont : ContinuousOn F (Ioi 0) :=
    ((inv.add sm.continuousOn.abs).add d.continuousOn.norm).add e.continuousOn.norm
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (cont.mono sub)
  refine ⟨max 1 B, le_max_left _ _, fun x hx => ?_⟩
  have mx : x ∈ J := ⟨hx.1.le,hx.2.le⟩
  have pos : 0 < x := sub mx
  have bound : F x ≤ max 1 B := (hB (mem_image_of_mem _ mx)).trans (le_max_right _ _)
  unfold F at bound
  have n₀ := (inv_pos.mpr pos).le
  have n₁ := abs_nonneg (g x)
  have n₂ := norm_nonneg (fderiv ℝ g x)
  have n₃ := norm_nonneg (D₂ g x)
  have first : ‖fderiv ℝ g x‖ ≤ max 1 B := by linarith only [bound,n₀,n₁,n₃]
  have second : ‖D₂ g x‖ ≤ max 1 B := by linarith only [bound,n₀,n₁,n₂]
  refine ⟨pos, by linarith only [bound,n₁,n₂,n₃], by linarith only [bound,n₀,n₂,n₃],
    fun h => ⟨_, _, Line.along (sm.contDiffAt (isOpen_Ioi.mem_nhds pos)) h, ?_, ?_⟩⟩
  · exact ((fderiv ℝ g x).le_opNorm h).trans (mul_le_mul_of_nonneg_right first (norm_nonneg h))
  · refine (bilinear_bound (D₂ g x) h h).trans ?_
    rw [mul_assoc, ← pow_two, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right second (sq_nonneg _)

end Orient.Vib.Mod
