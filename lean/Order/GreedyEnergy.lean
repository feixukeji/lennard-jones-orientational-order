import Order.PinGradient

noncomputable section
open LJ LJ.Local Finset Real
namespace Orient.Vib.Pinned

theorem descent_bound {ι : Type} [Fintype ι] {d E X : ι → ℝ} {h : ℝ}
    (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ E i) (step : 0 < h)
    (move : ∀ i, X i ≠ 0 → X i ^ 2 ≤ E i ∨
      ∃ j, d j + h ≤ d i ∧ (X i-X j)^2 ≤ E i) (i : ι) :
    X i ^ 2 ≤ (1+d i/h) * ∑ j, if d j ≤ d i then E j else 0 := by
  classical
  let S (i : ι) := univ.filter fun j => d j ≤ d i
  let W (i : ι) := ∑ j ∈ S i, E j
  let a (i : ι) := 1 + d i/h
  have nn (i) : 0 ≤ W i := sum_nonneg fun j _ => he j
  have one (i) : 1 ≤ a i := le_add_of_nonneg_right (div_nonneg (hd i) step.le)
  have mem (i) : i ∈ S i := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl (InvImage (· < ·) d)
  rw [← sum_filter]
  change X i ^ 2 ≤ a i * W i
  induction i using wf.induction with
  | _ i ih =>
    have local_bound : E i ≤ a i * W i :=
      (single_le_sum (f := E) (fun j _ => he j) (mem i)).trans
        (le_mul_of_one_le_left (nn i) (one i))
    by_cases zero : X i = 0
    · rw [zero, pow_two, zero_mul]
      exact (he i).trans local_bound
    rcases move i zero with stop | ⟨j, drop, edge⟩
    · exact stop.trans local_bound
    have lt : d j < d i := (lt_add_of_pos_right _ step).trans_le drop
    have prev : X j ^ 2 ≤ a j * W j := ih j lt
    have total : E i + W j ≤ W i := by
      have miss : i ∉ S j := fun hi => lt.not_ge (mem_filter.mp hi).2
      have sub : insert i (S j) ⊆ S i := insert_subset (mem i) fun k hk =>
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.trans lt.le⟩
      unfold W
      rw [← sum_insert miss]
      exact sum_le_sum_of_subset_of_nonneg sub fun k _ _ => he k
    have grow : 1 + a j ≤ a i := by
      have bound := div_le_div_of_nonneg_right drop step.le
      rw [add_div, div_self step.ne'] at bound
      unfold a
      linarith only [bound]
    have pos : 0 < a j := zero_lt_one.trans_le (one j)
    calc
      X i ^ 2 ≤ (1 + a j) * ((X i - X j)^2 + W j) := by
        apply le_of_mul_le_mul_left _ pos
        linear_combination (1 + a j) * prev + sq_nonneg (a j * (X i - X j) - X j)
      _ ≤ a i * W i := mul_le_mul grow ((add_le_add edge le_rfl).trans total)
        (add_nonneg (sq_nonneg _) (nn j)) (zero_le_one.trans (one i))

end Orient.Vib.Pinned
