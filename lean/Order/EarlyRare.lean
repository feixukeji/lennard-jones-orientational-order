import Order.TestLog

/-! The physical partition function estimate on every prescribed
finite initial segment of stages. The tail in Table 1 depends on the
length of the segment. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec
open Concrete Code

theorem early_rare (J : ℕ) : Uniform D fun r _ => ∀ j ≤ J, r.Input j → r.Rare j := by
  intro w
  filter_upwards [record_deficit w,test_log w,early_eventually w J,bigB w,reserve w,
    Vib.analytic_range w,lemma42 w,Vib.free_uniform w]
    with a deficit bill bound big res analytic code fe
  intro num v cold U hu j small inp
  let r := D.run a U
  let B := D.book a U
  have enc := code num v cold U hu j (fe num v cold U hu j inp).2
  by_contra fail
  obtain ⟨p,X,hx,m,large⟩ := deficit num v cold U hu j inp fail
  obtain ⟨N,net⟩ := hierarchy hx big
  let b := B.encode (precision a) j p X
  obtain ⟨Q,onP,_,short⟩ := bill num v cold U hu j inp p X hx N net m Set.univ
    MeasurableSet.univ 0 (by rw [sub_zero,Measure.restrict_univ]; exact large)
  obtain ⟨x,_,Y,_,_,neg⟩ := short ∅
  rw [card_empty,sum_empty,add_zero] at neg
  have gain := early_reserve (r := r) v cold res analytic.1 (bound.2 j small) enc rfl hx net Q onP
  have zero : 0 ≤ exits r j p Y := sum_nonneg fun i _ => Evo.exit_nonneg cold v U i p Y
  exact neg.not_ge (add_nonneg gain zero)

end Orient.Rec
