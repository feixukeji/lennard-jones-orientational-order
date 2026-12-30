import Order.MeanGap
import Order.SquareLevel
import Order.SquareOscillation

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete

theorem square_log {n s h R : ℕ} {D : Finset Lattice} {v : Lattice} {P : Patch} {e : ℝ}
    (hs : 0 < s) (sn : s ≤ n) (nr : n ≤ R)
    (hh : 0 < h) (hn : h ≤ R) (hs' : h ≤ 16*s) (size : s^2 ≤ 4*D.card)
    (sub : D ⊆ gridBox v s) (he : 0 ≤ e) (cost : gridEnergy P v n ≤ e^2) :
    ‖mean D P - mean (gridBox v n) P‖ ≤ 240*(1+log (relativeSize R h))*e := by
  have gap {m : ℕ} (hm : 0 < m) (mn : m ≤ n) {S : Finset Lattice}
      (big : m^2 ≤ 16*S.card) (inc : S ⊆ gridBox v m) :
      ‖mean S P - mean (gridBox v m) P‖ ≤ 24*e := by
    have energy : gridEnergy P v m ≤ e^2 :=
      (grid_mono P (by simpa [rad] using mn : rad (v-v)+m ≤ n)).trans cost
    exact mean_gap hm he big inc ((square_oscillation hm v P).trans
      (mul_le_mul_of_nonneg_left energy (by positivity)))
  let r (j : ℕ) := min n (2^j*s)
  have pos (j : ℕ) : 0 < r j := lt_min (hs.trans_le sn) (by positivity)
  have step (j : ℕ) :
      ‖mean (gridBox v (r j)) P - mean (gridBox v (r (j+1))) P‖ ≤ 24*e := by
    have bounds : r j ≤ r (j+1) ∧ r (j+1) ≤ 2*r j+1 := by
      simp only [r,pow_succ',mul_assoc]
      omega
    exact gap (pos (j+1)) (min_le_left ..) (grid_large v bounds.2)
      (grid_subset_grid (by simpa [rad] using bounds.1))
  have chain (j : ℕ) :
      ‖mean D P - mean (gridBox v (r j)) P‖ ≤ ((j:ℝ)+1)*(24*e) := by
    induction j with
    | zero =>
      simpa [r,min_eq_right sn] using gap hs sn (S := D) (by omega) sub
    | succ j ih =>
      refine (norm_sub_le_norm_sub_add_norm_sub _ (mean (gridBox v (r j)) P) _).trans ?_
      exact (add_le_add ih (step j)).trans_eq (by rw [Nat.cast_succ]; ring)
  obtain ⟨k,cover,levels⟩ := square_level (n := R) hs (sn.trans nr) hh hn hs'
  have total := chain k
  rw [show r k = n from min_eq_left (nr.trans cover)] at total
  exact total.trans ((mul_le_mul_of_nonneg_right levels (by positivity : 0 ≤ 24*e)).trans_eq
    (by ring))

end Orient.Rec
