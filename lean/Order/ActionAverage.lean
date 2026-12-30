import Order.ActionAverageSum

noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Action
open Swap.Jet Concrete

theorem average {α : Type} [MeasurableSpace α] {r : Run} {j : ℕ} {p : Period}
    (hη : 0 < r.a.η) (μ : Measure α) [IsFiniteMeasure μ] :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (F : Cloud → Cloud → Patch → α → ℝ) (K : ℝ), 0 ≤ K →
    (∀ C D, r.sectorOK j p (C ∪ D) → Disjoint C D → ∀ f : r.labels j C,
      Measurable (F C D f.val) ∧ ∀ x, RegularAt (C ∪ D) 7 (motion r j p F C D f.val x) K) →
    sectorBound r j p (summed r j p μ F) (L*K) := by
  obtain ⟨A, hA, words⟩ := Average.words (j := j) (p := p) μ hη
  obtain ⟨B, hB, compare⟩ := sector_partials (j := j) (p := p) hη
  refine ⟨B*A, one_le_mul_of_one_le_of_one_le hB hA, fun F K nn h => ?_⟩
  rw [mul_assoc]
  exact (compare _ _).1 (words F K nn h)

end Orient.Evo.Action
