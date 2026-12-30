import Order.EdgeAlgebra

noncomputable section
open LJ Real
namespace Orient.Vib.Mod
open Concrete FinVol

theorem mixed_young {M : ℕ} {F : ℝ × Field M → ℝ} {x : ℝ} {u : Field M}
    (sm : ContDiffAt ℝ 2 F (x,u)) {A : ℝ} (ha : 0 < A)
    (b : ∀ h v, |D₂ F (x,u) (h,v) (h,v)| ≤ A*(h^2*(sites M+edges u)+edges v))
    {ε : ℝ} (he : 0 < ε) (t : ℝ) (v : Field M) :
    |t * D₂ F (x,u) (1,0) (0,v)| ≤
      (A^2/ε)*t^2*(sites M+edges u) + ε*edges v := by
  let H := D₂ F (x,u)
  let r := t * A / ε
  let w : ℝ × Field M := (r, 0)
  let z : ℝ × Field M := (0, v)
  have sym : H z w = H w z := sm.isSymmSndFDerivAt (by simp) z w
  have pol : H (r,v) (r,v) - H (r,-v) (r,-v) = 4 * H w z := by
    rw [show (r,v) = w + z by simp [w, z], show (r,-v) = w - z by simp [w, z]]
    simp only [map_add, map_sub, add_apply, sub_apply, sym]
    ring
  have neg : edges (-v) = edges v := by simpa using edges_smul v (-1)
  have diff := (abs_sub _ _).trans (add_le_add (b r v) (b r (-v)))
  rw [pol, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4), neg] at diff
  have bound : |H w z| ≤ A * (r^2 * (sites M + edges u) + edges v) := by
    linarith only [diff, abs_nonneg (H w z)]
  have scale : w = r • ((1, 0) : ℝ × Field M) := by simp [w]
  rw [scale, map_smul, smul_apply, smul_eq_mul] at bound
  calc
    _ = ε / A * |r * H (1,0) z| := by
      rw [← abs_of_pos (div_pos he ha), ← abs_mul, ← mul_assoc,
        show ε / A * r = t by unfold r; field_simp]
    _ ≤ _ := (mul_le_mul_of_nonneg_left bound (div_pos he ha).le).trans_eq (by
      unfold r
      field_simp)

end Orient.Vib.Mod
