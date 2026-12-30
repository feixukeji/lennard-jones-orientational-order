import Order.WordSum
import Order.FibreEntropy
import Order.TestBill
import Order.EarlyReserve

/-! Failure of the rare event bound would give a single large fibre
of the actual measure. Its encoding is realized, and the corresponding
colour density is Borel. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec
open Concrete Code

def freeBill (r : Run) (j : ℕ) (b : Record) :=
  rareLog r j - b.word.length - 16*b.fixed

theorem record_deficit : Uniform D fun r B => ∀ j, r.Input j → ¬r.Rare j →
    ∃ p X, r.admissible j p X ∧
    let γ := precision r.a
    let b := B.encode γ j p X
    Measurable (colourWeight B r γ j p b) ∧
      ENNReal.ofReal (exp (freeBill r j b)) <
        ∫⁻ x, ENNReal.ofReal (colourWeight B r γ j p b x) := by
  intro w
  filter_upwards [lemma42 w,Vib.free_uniform w,available w,Fibre.interior Rigid.charts w,
    predictions w,atlas_ok w,reserve w] with a code fe av int pr ax res
  intro num v cold U hu j inp fail
  let r := run a U
  let B := book a U
  let γ := precision a
  have sp := (fe num v cold U hu j inp).2
  have enc := code num v cold U hu j sp
  have R : Fibre.Ready r j := ⟨v,sp,int,rfl,rfl⟩
  by_contra no
  apply fail
  intro p ref
  have hp := Evo.reference_minL av sp ref
  have word := word_meas R (pr v r rfl j p) (ax v r rfl j p) inp hp γ
  have m := layout_meas R (pr v r rfl j p) (ax v r rfl j p) inp hp γ
  refine word_sum (r := r) (B := B) v sp ref enc rfl res.low res.high (ax v r rfl j p)
    word m (rareLog r j) ?_
  intro X hx
  exact le_of_not_gt fun lt => no ⟨p,X,hx,colour_meas enc rfl res.low res.high hx m,lt⟩

end Orient.Rec
