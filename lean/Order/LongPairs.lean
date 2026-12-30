import Order.PairEnds
import Order.PairSummable

/-! The two ends of a directed pair can coincide after reduction modulo
the period. The estimate below also covers this case. -/
noncomputable section
open LJ Real Finset Filter MeasureTheory
namespace Orient.Vib.Mod
open Concrete FinVol Cpl

theorem long_pairs (w : Window) {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ x ∈ interval a.w, ∀ {M U C t},
      Valid a U x c C M → 0 < t → ∀ top n (j : Sites M) (r : ℝ), 0 < r →
      ∀ S : Finset Lattice, (∀ v ∈ S, r ≤ ‖pt v‖) →
      ∃ g, Budget (measure (regularBase a U top x n (M := M)) t) g (K/r^6) ∧
        ∀ z d, ‖d‖ = 1 → (pairDrive a x S ((pack M).symm z) (atom j d))^2 ≤ g z := by
  obtain ⟨B,hB,b⟩ := pair_decay w
  obtain ⟨D,hD,h⟩ := lattice_fourth
  let A := 256*B^2/c
  have ha : 0 < A := by unfold A; positivity
  refine ⟨D*(A*D),by positivity,?_⟩
  filter_upwards [b] with a law
  intro x hx M U C t val ht top n j r hr S large
  have nz (v) (hv : v ∈ S) : v ≠ 0 := by
    intro e
    have z : pt 0 = 0 := by ext k; fin_cases k <;> simp [pt,triPoint]
    have p := hr.trans_le (large _ hv)
    rw [e,z,norm_zero] at p
    exact lt_irrefl _ p
  have fourth := h S (fun hz => nz 0 hz rfl)
  choose! F pay hf using fun v hv => end_budget val top n ht j v (nz _ hv) hB (law _ hx _ (nz _ hv))
  have bill := Budget.sum (s := S) (F := fun v z => ‖pt v‖^4 * F v z)
    (A := fun v => ‖pt v‖^4 * (A / ‖pt v‖^14))
    (fun v hv => (pay v hv).mul (by positivity))
  refine ⟨_,(bill.mul hD.le).mono ?_,?_⟩
  · rw [mul_div_assoc,mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hD.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right fourth (pow_nonneg hr.le 6)) ha.le)
    rw [sum_div,mul_sum]
    refine sum_le_sum fun v hv => ?_
    have p := hr.trans_le (large _ hv)
    calc
      _ = A*((‖pt v‖^4)⁻¹/‖pt v‖^6) := by field_simp
      _ ≤ _ := by gcongr; exact large _ hv
  intro z d unit
  let f (v) := pairDrive a x {v} ((pack M).symm z) (atom j d)
  have eq : pairDrive a x S ((pack M).symm z) (atom j d) = ∑ v ∈ S, f v := by
    simp only [f,pairDrive,sum_singleton]
  have nn (v) (hv : v ∈ S) : 0 ≤ ‖pt v‖^4*F v z :=
    mul_nonneg (by positivity) ((sq_nonneg _).trans (hf v hv z d unit))
  rw [eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right fourth (sum_nonneg nn))
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun v _ => by positivity) nn ?_
  intro v hv
  have p := hr.trans_le (large _ hv)
  rw [inv_mul_cancel_left₀ (by positivity)]
  exact hf v hv z d unit

end Orient.Vib.Mod
