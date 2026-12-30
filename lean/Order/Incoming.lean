import Order.InteriorJets
import Order.Exchanges

/-! Lemma 8.1 for the physical incoming coefficients, including every
word of length at most seven, repeated coordinates and empty sectors. -/
noncomputable section
open Filter
namespace Orient
open Concrete

theorem Swap.Jet.raw_uniform (w : Window) :
    ∃ d : ℕ, ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
      ∀ j, (run a U).Input j → Swap.Jet.BeforeDivision (run a U) j d := by
  obtain ⟨d,interior⟩ := Swap.Jet.interior_jets w
  refine ⟨d,?_⟩
  filter_upwards [interior,Swap.Jet.before_division w,Vib.free_uniform w] with a inside extend free
  intro n v c U hu j hi
  have sp := (free n v c U hu j hi).2
  exact extend n v c U hu j hi sp (gates v hu j) d (inside n v c U hu j hi sp)

theorem incoming : Incoming D := by
  apply Swap.incoming_of_raw
  intro w
  obtain ⟨d,h⟩ := Swap.Jet.raw_uniform w
  refine ⟨d,?_⟩
  filter_upwards [h] with a jets
  exact fun n v c U hu j hi _ _ _ => jets n v c U hu j hi

theorem lemma81 : Uniform D fun r _ => ∀ j, r.Input j → r.Inflow j := by
  intro w
  filter_upwards [incoming w,Vib.free_uniform w,four_integrals w,proposition71 w]
    with a charge free four ratio
  intro n v c U hu j hi
  exact charge n v c U hu j hi (free n v c U hu j hi).2 (gates v hu j)
    (four n v c U hu j hi) (ratio n v c U hu j hi)

end Orient
