import Order.FlowSourcesWords

noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Flow
open Concrete Swap.Jet Thin

theorem sources_of_terms (w : Window) (P : ℝ) (hn : 1 ≤ P) :
    ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
    ∀ j, (run a U).Input j → ∀ p : Period, a.radius j ≤ p.L → let r := run a U
    (∀ t ∈ Icc (0:ℝ) 1, working r j p t → termBound r j p t P) → sources r j p := by
  filter_upwards [Source.scales w P hn, flow_integral w, flow_mass w, flow_density w,
    sector_evolution w, lemma81 w] with a scales integral mass density evolution incoming
  intro num v c U hu j hi p hp r terms
  have scale := scales num v c U j p hp
  have sol := (evolution num v c U hu j hi).1
  have inflow := incoming num v c U hu j hi
  refine ⟨Source.coefficient r j p P, scale.coefficient_nn, ?_⟩
  intro t ht work n lo high k x σ o ok col
  have coef := (density num v c U hu j hi p hp t ht).1
  have control : ∀ z ∈ p.domain, massControl r j p t z :=
    mass num v c U hu j hi inflow sol p hp coef t ht work.1
  have f : Source.Formula r j p t x σ (List.ofFn o) :=
    integral num v c U hu j hi p hp t ht work k x σ ok.1 col _ (by simpa using high)
  exact Source.estimate scale control (terms t ht work) lo high ok col f

end Orient.Evo.Flow
