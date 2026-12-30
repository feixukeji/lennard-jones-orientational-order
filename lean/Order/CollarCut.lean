import Order.Collar

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Block
open Concrete

def distance (u v : Lattice) : ℝ :=
  max |(u.1:ℝ)-v.1| |(u.2:ℝ)-v.2|

theorem collar_cut {n a b : ℕ} (h : a < b) :
    ∃ ζ : Lattice → ℝ, (∀ v, ζ v ∈ Set.Icc 0 1) ∧
      (∀ v ∈ enlarged n a, ζ v = 1) ∧
      (∀ v, ζ v ≠ 0 → ∀ w, distance v w ≤ ((b:ℝ)-a)/2 → w ∈ enlarged n b) ∧
      (∀ v w, |ζ v - ζ w| ≤ (2/((b:ℝ)-a))*distance v w) := by
  have hr : 0 < (b:ℝ) - a := sub_pos.mpr (by exact_mod_cast h)
  have hc : 0 < 2 / ((b:ℝ) - a) := by positivity
  -- Boundary inequalities also make sense when the inner square is empty.
  let gap (i : ℤ) := max (-(a:ℝ) - i) ((i:ℝ) - ((n:ℝ) + a - 1))
  let D (v : Lattice) := max (max (gap v.1) (gap v.2)) 0
  have lip (v w : Lattice) : |D v - D w| ≤ distance v w := by
    have coord (i j : ℤ) : |gap i - gap j| ≤ |(i:ℝ) - j| := by
      unfold gap
      refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
      rw [sub_sub_sub_cancel_left, sub_sub_sub_cancel_right, abs_sub_comm (j:ℝ), max_self]
    exact (abs_max_sub_max_le_abs _ _ _).trans
      ((abs_max_sub_max_le_max _ _ _ _).trans (max_le_max (coord _ _) (coord _ _)))
  refine ⟨fun v => max (1 - 2 / ((b:ℝ) - a) * D v) 0, ?_, ?_, ?_, ?_⟩
  · intro v
    have hd : 0 ≤ D v := le_max_right _ _
    exact ⟨le_max_right _ _, max_le (sub_le_self _ (mul_nonneg hc.le hd)) zero_le_one⟩
  · intro v hv
    have inner (i : ℤ) (hi : i ∈ Ico (-(a:ℤ)) ((n:ℤ) + a)) : gap i ≤ 0 := by
      obtain ⟨lo, up⟩ := mem_Ico.mp hi
      refine max_le (sub_nonpos.mpr ?_) (sub_nonpos.mpr ?_)
      · exact_mod_cast lo
      exact_mod_cast (show i ≤ (n:ℤ) + a - 1 by omega)
    obtain ⟨x, y⟩ := mem_product.mp hv
    have zero : D v = 0 := max_eq_right (max_le (inner _ x) (inner _ y))
    simp [zero]
  · intro v hv w hw
    have small : 2 / ((b:ℝ) - a) * D v < 1 := by
      by_contra! ge
      exact hv (max_eq_right (sub_nonpos.mpr ge))
    rw [div_mul_eq_mul_div, div_lt_iff₀ hr, one_mul] at small
    have close : D w < (b:ℝ) - a := by
      linarith only [small, (abs_le.mp ((lip v w).trans hw)).1]
    have outer (i : ℤ) (hi : gap i < (b:ℝ) - a) : i ∈ Ico (-(b:ℤ)) ((n:ℤ) + b) := by
      obtain ⟨lo, up⟩ := max_lt_iff.mp hi
      refine mem_Ico.mpr ⟨?_, ?_⟩
      · exact_mod_cast (show -(b:ℝ) ≤ i by linarith only [lo])
      exact_mod_cast (show (i:ℝ) < n + (b:ℝ) by linarith only [up])
    obtain ⟨x, y⟩ := max_lt_iff.mp (max_lt_iff.mp close).1
    exact mem_product.mpr ⟨outer _ x, outer _ y⟩
  · intro v w
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_pos hc, abs_sub_comm (D w)]
    exact mul_le_mul_of_nonneg_left (lip v w) hc.le

end Orient.Vib.Block
