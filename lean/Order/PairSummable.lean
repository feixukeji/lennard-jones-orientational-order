import Order.DirectedPairs
import LJLocal.Packing

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Mod

theorem lattice_fourth :
    ∃ K > 0, ∀ S : Finset Lattice, 0 ∉ S → (∑ v ∈ S, (‖pt v‖^4)⁻¹) ≤ K := by
  obtain ⟨K,hk,h⟩ := packing (ρ := 1) one_pos
  refine ⟨4*K,by positivity,?_⟩
  intro S n
  have sep : Sep 1 pt S := by
    intro i _ j _ ne
    unfold pt
    rw [triPoint_sub]
    exact tri_le (sub_ne_zero.mpr ne) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h S pt sep 0) (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have w : 1 ≤ ‖pt i‖ := tri_le (ne_of_mem_of_not_mem hi n) _
  have p := zero_lt_one.trans_le w
  rw [sub_zero,← one_div,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have e : 1+‖pt i‖^2 ≤ 2*‖pt i‖^2 := by linarith [one_le_pow₀ w (n := 2)]
  exact (pow_le_pow_left₀ (by positivity) e 2).trans_eq (by ring)

end Orient.Vib.Mod
