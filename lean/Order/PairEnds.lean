import Order.PairGradient
import Order.PairPath

noncomputable section
open LJ Real Finset MeasureTheory
namespace Orient.Vib.Mod
open Concrete FinVol Cpl

def pairDrive {M : ℕ} (a : Params) (x : ℝ) (S : Finset Lattice)
    (u v : Field M) :=
  ∑ b ∈ S, (∑ i, fderiv ℝ (pair a (triPoint x b)) (relative i u b) (relative i v b))/2

theorem end_budget {a : Params} {U : Correction} {x c C t B : ℝ} {M : ℕ}
    (p : Valid a U x c C M) (top n : ℕ) (ht : 0 < t) (j : Sites M)
    (b : Lattice) (hb : b ≠ 0) (pos : 0 < B)
    (bound : ∀ q v, |D₂ (pair a (triPoint x b)) q v v| ≤ B/‖pt b‖^8*‖v‖^2) :
    ∃ g, Budget (measure (regularBase a U top x n (M := M)) t) g
      (256*B^2/c / ‖pt b‖^14) ∧
      ∀ z d, ‖d‖ = 1 →
        (pairDrive a x {b} ((pack M).symm z) (atom j d))^2 ≤ g z := by
  have h := Nat.zero_lt_of_lt j.1.isLt
  let I : Finset (Sites M) := {j, (translation h b).symm j}
  have size : (I.card : ℝ) ≤ 2 := by exact_mod_cast (show I.card ≤ 2 from card_le_two)
  have hp : 0 < ‖pt b‖ := zero_lt_one.trans_le (tri_le hb 1)
  have hc := p.forms.lo
  let A := B / ‖pt b‖^8
  have ha : 0 ≤ A := by unfold A; positivity
  have paid := (Budget.sum (s := I) fun i _ => p.relative_budget top n ht i b).mul
    (by positivity : 0 ≤ 2*A^2)
  refine ⟨_, paid.mono ?_, ?_⟩
  · rw [sum_const, nsmul_eq_mul]
    calc
      _ ≤ 2*A^2 * (2 * (32/c * ‖pt b‖^2)) := by gcongr
      _ = 128*B^2/c / ‖pt b‖^14 := by unfold A; field_simp; ring
      _ ≤ _ := by gcongr; norm_num
  intro z d hd
  let F (i : Sites M) := fderiv ℝ (pair a (triPoint x b)) (relative i ((pack M).symm z) b)
    (relative i (atom j d) b) / 2
  have ends : pairDrive a x {b} ((pack M).symm z) (atom j d) = ∑ i ∈ I, F i := by
    rw [pairDrive, sum_singleton, sum_div]
    symm
    apply sum_subset (subset_univ I)
    intro i _ out
    have ij : i ≠ j := fun e => out (mem_insert.mpr (.inl e))
    have tr : translation h b i ≠ j := fun e =>
      out (mem_insert.mpr (.inr (mem_singleton.mpr ((translation h b).eq_symm_apply.mpr e))))
    have zero : relative i (atom j d) b = 0 := by
      rw [relative, reindex h]
      simp [atom, ij, tr]
    simp [F, zero]
  have small (i : Sites M) : ‖atom j d i‖ ≤ 1 := by
    unfold atom
    split <;> simp [hd]
  have each (i : Sites M) : (F i)^2 ≤ A^2 * ‖relative i ((pack M).symm z) b‖^2 := by
    have r : ‖relative i (atom j d) b‖ ≤ 2 := by
      rw [relative, reindex h]
      exact (norm_sub_le _ _).trans ((add_le_add (small _) (small _)).trans_eq (by norm_num))
    rw [← sq_abs (F i), ← mul_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    unfold F
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ two_pos]
    exact (pair_force p.margin (tri_le hb x) ha bound _ _).trans
      (mul_le_mul_of_nonneg_left r (by positivity))
  rw [ends]
  change _ ≤ 2*A^2 * ∑ i ∈ I, ‖relative i ((pack M).symm z) b‖^2
  rw [mul_assoc, mul_sum]
  exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul size (sum_le_sum fun i _ => each i)
    (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))

end Orient.Vib.Mod
