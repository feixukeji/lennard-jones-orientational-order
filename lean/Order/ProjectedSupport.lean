import Orient.Swap.Str.Pass
import Mathlib.Probability.Kernel.CondDistrib

/-! Transfer the existence of witnesses through a marginal, including
when the predicate obtained by projection is not known to be Borel. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped MeasureTheory ProbabilityTheory
namespace Orient.Swap.Str

theorem projected_support {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [MeasurableEq Y] {P : Measure X} {Q : Measure Y}
    [IsProbabilityMeasure P] {f : X → Y} (mp : MeasurePreserving f P Q)
    {A : Y → Prop} (h : ∀ᵐ x ∂P, A (f x)) : ∀ᵐ y ∂Q, A y := by
  have : Nonempty X := ⟨h.exists.choose⟩
  rw [← mp.map_eq]
  have lift : ∀ᵐ z ∂(P.map f ⊗ₘ condDistrib id f P), f z.2 = z.1 ∧ A (f z.2) := by
    rw [compProd_map_condDistrib mp.measurable.aemeasurable measurable_id.aemeasurable]
    let g := fun x => (f x,x)
    have mg : Measurable g := mp.measurable.prodMk measurable_id
    have same : ∀ᵐ z ∂P.map g, f z.2 = z.1 :=
      (ae_map_iff mg.aemeasurable (measurableSet_eq_fun
        (mp.measurable.comp measurable_snd) measurable_fst)).mpr (.of_forall fun _ => rfl)
    have snd : MeasurePreserving Prod.snd (P.map g) P := by
      refine ⟨measurable_snd,?_⟩
      rw [Measure.map_map measurable_snd mg]
      exact Measure.map_id
    exact same.and (snd.quasiMeasurePreserving.ae h)
  filter_upwards [Measure.ae_ae_of_ae_compProd lift] with y hy
  obtain ⟨x,eq,hx⟩ := hy.exists
  exact eq ▸ hx

end Orient.Swap.Str
