import Order.PeriodPacking
import Order.NearestLabel

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Pinned

def localSum {b : Record} (p : Period) (y : b.Space) (E : Fin b.free → ℝ)
    (z : Plane) (r : ℝ) :=
  ∑ i, if sepDist p z (y i) < r then E i else 0

lemma wedge_charge {b : Record} {p : Period} {y : b.Space} {l r : ℝ} {n : ℕ}
    (hl : 0 < l) (low : l ≤ p.L) {E : Fin b.free → ℝ} (he : ∀ i, 0 ≤ E i)
    (Y : ℕ × ℕ → Plane) (z : Plane)
    (sep : ∀ i j, i ≠ j → l/32 ≤ ‖Y i - Y j‖)
    (inside : ∀ i ∈ Wedge.wedge n, ‖Y i-z‖ ≤ 10*p.L)
    (near : ∀ i ∈ Wedge.wedge n, ‖Y i-z‖ + 2*l ≤ r) :
    ∑ w ∈ Wedge.wedge n, spend p y l E (Y w) ≤ 53^2*261^2 * localSum p y E z r := by
  unfold spend localSum
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  let S := (Wedge.wedge n).filter fun w => sepDist p (Y w) (y i) < 2*l
  change (S.card:ℝ)*E i ≤ _
  rcases S.eq_empty_or_nonempty with empty | ⟨w,hw⟩
  · rw [empty,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) (by split; exact he i; exact le_rfl)
  obtain ⟨mem,hit⟩ := mem_filter.mp hw
  have active : sepDist p z (y i) < r := by
    have le := p.sep_le_norm z (Y w)
    rw [norm_sub_rev] at le
    exact (p.sep_triangle z (Y w) (y i)).trans_lt
      ((add_lt_add_of_le_of_lt le hit).trans_le (near w mem))
  rw [ite_eq_left active]
  apply mul_le_mul_of_nonneg_right _ (he i)
  exact Wedge.period_packing hl low Y (fun v _ w _ => sep v w) z
    (fun v hv => inside v (mem_filter.mp hv).1) (y i) (fun _ hv => (mem_filter.mp hv).2)

end Orient.Vib.Pinned
