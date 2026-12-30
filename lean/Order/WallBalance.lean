import Orient.Records

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec

theorem wall_balance {α : Type} [MeasurableSpace α] {Q : Measure α} [IsProbabilityMeasure Q]
    {f V : α → ℝ} (h : Integrable f Q) (v : Integrable V Q)
    (L : List (α → ℝ≥0∞)) (skip : Finset (Fin L.length)) (A : ℝ)
    (point : ∀ᵐ x ∂Q, (∀ i : Fin L.length, L.get i x ≠ ⊤) ∧
      f x + (∑ i ∈ skipᶜ, (L.get i x).toReal) ≤ A + V x) :
    let cost := ∫⁻ x, ∑ i ∈ skipᶜ, L.get i x ∂Q
    cost ≠ ⊤ ∧ (∫ x, f x ∂Q) + cost.toReal ≤ A + (∫ x, V x ∂Q) := by
  intro cost
  have dom : ∀ᵐ x ∂Q, 0 ≤ A + V x - f x ∧
      (∑ i ∈ skipᶜ, L.get i x) ≤ ENNReal.ofReal (A + V x - f x) := by
    refine point.mono fun x hx => ?_
    have fin : ∀ i ∈ skipᶜ, L.get i x ≠ ⊤ := fun i _ => hx.1 i
    have le : (∑ i ∈ skipᶜ, L.get i x).toReal ≤ A + V x - f x := by
      rw [ENNReal.toReal_sum fin,le_sub_iff_add_le']
      exact hx.2
    have nn := ENNReal.toReal_nonneg.trans le
    exact ⟨nn,(ENNReal.le_ofReal_iff_toReal_le (ENNReal.sum_ne_top.mpr fin) nn).mpr le⟩
  have add : Integrable (fun x => A + V x) Q := (integrable_const A).add v
  have int : Integrable (fun x => A + V x - f x) Q := add.sub h
  have nn : ∀ᵐ x ∂Q, 0 ≤ A + V x - f x := dom.mono fun _ hx => hx.1
  have upper : cost ≤ ENNReal.ofReal (∫ x, A + V x - f x ∂Q) := by
    rw [ofReal_integral_eq_lintegral_ofReal int nn]
    exact lintegral_mono_ae (dom.mono fun _ hx => hx.2)
  refine ⟨(upper.trans_lt ENNReal.ofReal_lt_top).ne,?_⟩
  have le := ENNReal.toReal_mono ENNReal.ofReal_ne_top upper
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae nn),integral_sub add h,
    integral_add (integrable_const A) v,integral_const,probReal_univ,one_smul] at le
  exact le_sub_iff_add_le'.mp le

end Orient.Rec
