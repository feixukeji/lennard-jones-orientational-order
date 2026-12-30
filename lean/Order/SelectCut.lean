import Order.TimeScale
import Order.FrameTest

noncomputable section
open LJ Real Finset Filter
namespace Orient.Vib.Block
open Concrete FinVol Cpl

def collar (M j : ℕ) := enlarged (patchSize M) (margin M j)

theorem select_cut {B : ℝ} (hb : 1 ≤ B) :
    ∀ᶠ M : ℕ in atTop, ∃ p : ℕ, 12 ≤ p ∧ (M:ℝ)^2 ≤ growth^p ∧
      collar M 0 = square (patchSize M) ∧ (∀ j, 2*margin M j ≤ patchSize M) ∧
      ∀ j < p, collar M j ⊆ collar M (j+1) ∧
        ∃ r : ℝ, 1 ≤ r ∧ 8*B*r ≤ (M:ℝ) ∧ (M:ℝ) ≤ (16384*B)*2^j*r ∧
          ∃ ζ : Lattice → ℝ, (∀ v, (ζ v)^2 ≤ 1) ∧ (∀ v ∈ collar M j, ζ v = 1) ∧
            Protected (collar M (j+1)) (4*B*r) ζ ∧
            ∀ v w, |ζ v-ζ w| ≤ (2048*2^j/M)*distance v w := by
  filter_upwards [scale_choice hb] with M h
  obtain ⟨p, hp, size, zero, half, steps⟩ := h
  refine ⟨p, hp, size, by simp [collar, zero, enlarged, square], half, ?_⟩
  intro j hj
  obtain ⟨r, hr, fit, gap, ab, room, rate⟩ := steps j hj
  obtain ⟨ζ, unit, one, safe, lip⟩ := collar_cut (n := patchSize M) ab
  refine ⟨enlarge ab.le, r, hr, fit, gap, ζ, ?_, one, ?_, ?_⟩
  · exact fun v => pow_le_one₀ (unit v).1 (unit v).2
  · intro v hv w hw
    exact safe v hv w (by linarith only [hw, room])
  · intro v w
    have nn : 0 ≤ distance v w := (abs_nonneg _).trans (le_max_left _ _)
    exact (lip v w).trans (mul_le_mul_of_nonneg_right rate nn)

end Orient.Vib.Block
