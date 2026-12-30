import Order.FlowIntegralRate

noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Flow
open Concrete Swap.Jet Thin

theorem flow_integral (w : Window) :
    ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
    ∀ j, (run a U).Input j → ∀ p : Period, a.radius j ≤ p.L →
    let r := run a U
    ∀ t ∈ Icc (0:ℝ) 1, working r j p t →
    ∀ k (x : Args k) (σ : Fin k → Bits), x ∈ SectorSpace.domain r p k →
      SectorSpace.coloured r j σ → ∀ l : List (Op k), l.length ≤ 7 →
      (∀ z : Plane, ∀ i : Index, Integrable
        (fun q => mixed l (term r j p t x σ i (z,q)) x Finset.univ)
        (reference (a.topBit j+1) p.domain)) ∧
      IntegrableOn (atCentre r j p t x σ l) p.domain ∧
      mixed l (sector p (rateField r j t) σ) x Finset.univ =
        (∫ z in p.domain, atCentre r j p t x σ l z) / (a.R j:ℝ)^2 := by
  filter_upwards [flow_density w, flow_mass w, sector_evolution w, lemma81 w]
    with a density mass evolution inflow
  intro n v c U hu j hi p hp r t ht work k x σ hx col l hl
  obtain ⟨coef, K, nn, terms⟩ := density n v c U hu j hi p hp t ht
  have sol := (evolution n v c U hu j hi).1
  have empty : Exchange.EmptyMass r j p t := by
    intro z hz Y ok
    obtain ⟨ints, _, eq⟩ := mass n v c U hu j hi (inflow n v c U hu j hi) sol
      p hp coef t ht work.1 z hz Y Y ok (Finset.Subset.refl Y) [] (by simp) (by simp)
    exact ⟨fun i => (ints i).2, eq rfl⟩
  have η : 0 < r.a.η := v.2.2.1
  obtain ⟨inner, outer, eq⟩ := Exchange.exchange η hx col nn terms l hl hx Finset.univ
  refine ⟨inner, outer, ?_⟩
  have same := MixedExp.congr_on (SectorSpace.domain_open r p k)
    (f := sector p (rateField r j t) σ)
    (g := fun y B => Exchange.total r j p t x σ y B / (r.a.R j:ℝ)^2)
    (fun _ hy B => Exchange.rate_eq η hx col nn terms empty hy B) l hx Finset.univ
  rw [same, mixed_div, eq]
  rfl

end Orient.Evo.Flow
