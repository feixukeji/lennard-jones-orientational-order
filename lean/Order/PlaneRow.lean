import Orient.Vib.Site
import LJLocal.Packing

noncomputable section
open LJ LJ.Local Finset
open scoped Classical
namespace Orient.Vib

theorem plane_row {η : ℝ} (h : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {A : Type} [Fintype A] (z : A → Plane),
      (∀ i j, i ≠ j → η < ‖z i-z j‖) → ∀ y : Plane,
        (∑ i, ((1+‖z i-y‖)^6)⁻¹) ≤ C := by
  obtain ⟨K,_,bound,_,_⟩ := packing_all h
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  intro A _ z sep y
  have hs : Sep η z univ := fun i _ j _ ne => (sep i j ne).le
  refine le_trans ?_ ((bound univ z hs y).trans (le_max_right _ _))
  refine sum_le_sum fun i _ => inv_anti₀ (by positivity) ?_
  rw [show (6:ℕ) = 2*3 by rfl,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg (z i-y)]) 3

end Orient.Vib
