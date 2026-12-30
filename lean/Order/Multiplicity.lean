import Orient.Records

open MeasureTheory
namespace Orient

theorem measure_sixfold {α ι : Type} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {A : Set α} (hm : MeasurableSet A)
    (s : Finset ι) (B : ι → Set α) (mb : ∀ i ∈ s, MeasurableSet (B i))
    (h : ∀ z ∈ A, ∃ t : Finset ι, t ⊆ s ∧ t.card = 6 ∧ ∀ i ∈ t, z ∈ B i) :
    6 * μ.real A ≤ ∑ i ∈ s, μ.real (B i) := by
  classical
  let f := fun i => (B i).indicator fun _ => (1:ℝ)
  have nn (i z) : 0 ≤ f i z := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hi (i) (a : i ∈ s) : Integrable (f i) μ :=
    (integrable_const _).indicator (mb i a)
  have le (z) : A.indicator (fun _ => (6:ℝ)) z ≤ ∑ i ∈ s, f i z := by
    by_cases hz : z ∈ A
    · obtain ⟨t, sub, card, ht⟩ := h z hz
      rw [Set.indicator_of_mem hz]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ => nn i z)
      rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ)) (fun i a =>
        Set.indicator_of_mem (ht i a) (fun _ => (1:ℝ)))]
      simp [card]
    · rw [Set.indicator_of_notMem hz]
      exact Finset.sum_nonneg fun i _ => nn i z
  have e := integral_mono ((integrable_const (6:ℝ)).indicator hm)
    (integrable_finsetSum s hi) le
  rw [integral_indicator_const _ hm,smul_eq_mul,mul_comm,integral_finsetSum s hi] at e
  exact e.trans_eq (Finset.sum_congr rfl fun i a => integral_indicator_one (mb i a))

end Orient
