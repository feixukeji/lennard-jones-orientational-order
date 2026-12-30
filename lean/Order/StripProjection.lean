import Order.EntropySpace

noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal
namespace Orient.Swap

theorem project_cost {X A B : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace B] [Nonempty B] {J : Measure (X × X)}
    {L : Measure ((X × X) × A × B)} [IsProbabilityMeasure J] [IsProbabilityMeasure L]
    (h : L.map Prod.fst = J) (ρ : Measure A) (σ : Measure B)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
    {F G : X × X → X} (hF : Measurable F) (hG : Measurable G) :
    klDiv (L.map (stripOutput F Prod.fst)) ((J.map F).prod ρ) +
      klDiv (L.map (stripOutput G Prod.snd)) ((J.map G).prod σ) ≤
        klDiv L (J.prod (ρ.prod σ)) := by
  let e : (X × X) × A × B ≃ᵐ ((X × X) × A) × B := MeasurableEquiv.prodAssoc.symm
  let M := L.map e
  have he : MeasurePreserving e (J.prod (ρ.prod σ)) ((J.prod ρ).prod σ) :=
    (measurePreserving_prodAssoc J ρ σ).symm _
  have hJ : M.fst.map Prod.fst = J := by
    unfold M Measure.fst
    rw [Measure.map_map measurable_fst measurable_fst,
      Measure.map_map (measurable_fst.comp measurable_fst) e.measurable]
    exact h
  -- Split off the conditional cost of B given the base pair and A.
  have hchain := klDiv_compProd_eq_add M.fst (J.prod ρ) M.condKernel
    (ProbabilityTheory.Kernel.const _ σ)
  rw [M.disintegrate M.condKernel, Measure.compProd_const, Measure.compProd_const] at hchain
  have hM := klDiv_map_le L (J.prod (ρ.prod σ)) e.measurable
  rw [he.map_eq] at hM
  refine le_trans ?_ hM
  change _ ≤ klDiv M ((J.prod ρ).prod σ)
  rw [hchain]
  refine add_le_add ?_ ?_
  · have hA := klDiv_map_le M.fst (J.prod ρ) (hF.prodMap measurable_id)
    rw [← Measure.map_prod_map J ρ hF measurable_id, Measure.map_id] at hA
    unfold M Measure.fst at hA
    rw [Measure.map_map (hF.prodMap measurable_id) measurable_fst,
      Measure.map_map ((hF.prodMap measurable_id).comp measurable_fst) e.measurable] at hA
    exact hA
  · have hG' : Measurable (G ∘ (Prod.fst : (X × X) × A → X × X)) :=
      hG.comp measurable_fst
    have hB := klDiv_map_le M (M.fst.prod σ) (hG'.prodMap measurable_id)
    rw [← Measure.map_prod_map M.fst σ hG' measurable_id, Measure.map_id,
      ← Measure.map_map hG measurable_fst, hJ] at hB
    unfold M at hB
    rw [Measure.map_map (hG'.prodMap measurable_id) e.measurable] at hB
    exact hB

end Orient.Swap
