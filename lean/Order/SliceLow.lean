import Order.LayerFields

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete FinVol Cpl

variable {M a N d e : ℕ} {ζ : Lattice → ℝ}

theorem chosen_details (hm : 16 ≤ M) (h : 2*a ≤ patchSize M)
    (one : ∀ v ∈ square (patchSize M), ζ v = 1) (unit : ∀ v, ζ v^2 ≤ 1)
    (f : Lattice → Fin N) (P : Law d (N*2)) (Q : Law e (N*2))
    (m : ℝ) {B : ℝ} (hb : 34*262144 ≤ B)
    (z : Sample d e) (j : ℕ) (hj : j < rootLevel M+1) :
    let S := region (enlarged (patchSize M) a) f
    let Y := B*M^2*S.total P Q M m z
    Cpl.energy P Q (testSlice M a m ζ f j) z ≤ (1/4:ℝ)^j*Y ∧
      Cpl.energy P Q (testSlice M a m ζ f j) z ≤ Y/(Cpl.factor M m)^4 := by
  let D := enlarged (patchSize M) a
  let X := field f (gap P Q z)
  have mp : 0 < (M:ℝ) := Nat.cast_pos.mpr (by omega)
  have nn : 0 ≤ (region D f).total P Q M m z := Box.total_nn mp z
  simp only [Cpl.energy, ← gap_eval, read_slice]
  refine detail_budget (m := m) hm h f (chooseRead D M m ζ f (gap P Q z)) j hj hb nn ?_
  simp only [read_choice, testPatch]
  split
  next high =>
    exact (box_totals D f P Q z high).symm.le.trans (le_mul_of_one_le_left nn (by norm_num))
  next low =>
    obtain ⟨pos,size⟩ := weights_ok h one
    have mass := relative_mass pos size unit X (Concrete.mean D X)
    have grad : 0 ≤ Swap.Str.gradient D X := sum_nonneg fun _ _ => sq_nonneg _
    rw [center_gradient, centered_total D f P Q z (not_le.mp low), mul_add]
    refine add_le_add (le_mul_of_one_le_left grad (by norm_num)) ?_
    rw [mul_left_comm (34:ℝ)]
    exact mul_le_mul_of_nonneg_left mass (weight_pos mp m).le

end Orient.Vib.Block
