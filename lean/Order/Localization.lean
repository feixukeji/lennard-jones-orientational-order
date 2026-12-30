import Order.EndMass

/-! Lemma 6.1 and the four positive supports of Section 6. -/
noncomputable section
open LJ Filter
open scoped ENNReal
namespace Orient

theorem lemma61 : Uniform D fun r _ => ∀ j, r.Input j → ∀ p : Period,
    r.a.radius j ≤ p.L → ∀ ν, r.ChannelOK j p ν → (∃ A, 0 < r.old j p ν A) →
    ENNReal.ofReal (Real.exp (-r.refillCost j)) ≤ r.Zn j p ν := by
  intro w
  filter_upwards [Swap.fill_uniform w,Vib.free_uniform w] with a fill free
  intro num val cold U hu j input p hp ν ok
  exact fill num val cold U hu j input (free num val cold U hu j input).2 p hp ν ok

theorem four_integrals : Uniform D fun r _ => ∀ j, r.Input j → r.Four j := by
  intro w
  filter_upwards [Swap.End.mass_uniform w,Swap.middle_uniform w,Swap.cover_uniform w,
    Swap.smooth_uniform w,lemma61 w,Swap.pin_scale w,Vib.free_uniform w]
    with a mass mid cover smooth fill pin free
  intro n v cold U hu j inp
  have sp := (free n v cold U hu j inp).2
  apply Swap.four n v cold pin inp sp
  intro p hp ν ok
  exact ⟨smooth n v cold U hu j inp p hp ν ok,fill n v cold U hu j inp p hp ν ok,
    fun pos => ⟨cover n v cold U hu j sp p ν,fun q ref angle =>
      Swap.ends_of_mass (mid n v cold U hu j sp p hp ν pos q ref angle)
        (mass n v cold U hu j inp sp p hp ν pos q ref angle)⟩⟩

theorem localization : Localization D := by
  intro _ w
  filter_upwards [four_integrals w] with a four
  exact fun n v cold U hu j inp _ _ _ => four n v cold U hu j inp

end Orient
