import Order.RecordDeficit

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec
open Concrete Code

def shortfall (r : Run) (B : Book) (j : ℕ) (p : Period) (X : Cloud) (N : ℕ → Finset Plane)
    (b : Record) (S : Set b.Space) (t : ℝ) (Q : Measure b.Space) :=
  let y := ∫ x, x ∂Q
  let L := B.walls r j p b y
  ∀ skip : Finset (Fin L.length), ∃ x ∈ S, ∃ Y, r.admissible j p Y ∧
    B.encode (precision r.a) j p Y = {b with lift := x} ∧
    testReserve r j p X N (b.placed p y) skip.card + exits r j p Y +
      (∑ i ∈ skip, (L.get i x).toReal) < t

theorem test_log : Uniform D fun r B => ∀ j, r.Input j → ∀ p X, r.admissible j p X →
    ∀ N, Hierarchy p (step r j) (active r j p X) N →
    let γ := precision r.a
    let b := B.encode γ j p X
    Measurable (colourWeight B r γ j p b) →
    ∀ S : Set b.Space, MeasurableSet S → ∀ t : ℝ,
    ENNReal.ofReal (exp (freeBill r j b-t)) <
      (∫⁻ x in S, ENNReal.ofReal (colourWeight B r γ j p b x)) →
    ∃ Q, OnPiece B r γ j p b Q ∧ (∀ᵐ x ∂Q, x ∈ S) ∧ shortfall r B j p X N b S t Q := by
  intro w
  filter_upwards [lemma42 w,Vib.free_uniform w,available w,reserve w,early_eventually w 0,
    record_price w,colour_minimum w] with a code fe av res big price colours
  intro num v cold U hu j inp p X hx N net γ b m S ms t mass
  let r := D.run a U
  let B := D.book a U
  have sp := (fe num v cold U hu j inp).2
  have enc := code num v cold U hu j sp
  have hp := Evo.reference_minL av sp hx.1
  have gates := Concrete.gates v hu j
  have min := colours num v cold U hu j inp sp gates p b γ res.low res.high
  have sel : recordLog r j p X b + b.selected.card ≤ freeBill r j b :=
    selection_allowance (r := r) (j := j) (p := p) (X := X) (b := b) big.1 rfl
  obtain ⟨_,_,_,_,_,count,_,_,_,mean⟩ := (enc γ res.low res.high p).2 X hx
  by_contra no
  refine (not_le.mpr mass) (fibre_entropy enc v.2.2.1 res.low res.high inp hp m ms _ ?_)
  intro Q H onP ent supp il iv
  have wall := (mean Q onP).2.2.1
  have bad : ¬ shortfall r B j p X N b S t Q := fun h => no ⟨Q,onP,supp,h⟩
  unfold shortfall at bad
  dsimp only at bad
  obtain ⟨skip,h⟩ := not_forall.mp bad
  refine le_trans (test_bill (r := r) (N := N) (b := b) (B := B) (t := t) (X := X)
    onP.1 count il iv skip (price num v cold U hu j inp p X hx N net Q H onP ent skip) ?_)
    (sub_le_sub sel le_rfl)
  filter_upwards [onP.2.2,supp] with x mem hs
  obtain ⟨Y,hy,ey,cost⟩ := min x mem
  exact ⟨exits r j p Y,(cost _ wall).1,(cost _ wall).2,
    le_of_not_gt fun lt => h ⟨x,hs,Y,hy,ey,lt⟩⟩

end Orient.Rec
