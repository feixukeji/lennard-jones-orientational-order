import Order.PriceFibre
import Order.Vibration
import Order.Static

noncomputable section
open LJ Real Filter MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec
open Concrete Code

def recordLog (r : Run) (j : ℕ) (p : Period) (X : Cloud) (b : Record) :=
  rareLog r j - b.word.length - r.a.C*(b.fixed+W r j p X)

theorem record_price : Uniform D fun r B => ∀ j, r.Input j → ∀ p X, r.admissible j p X →
    ∀ N, Hierarchy p (step r j) (active r j p X) N →
    let γ := precision r.a
    let b := B.encode γ j p X
    ∀ Q H, OnPiece B r γ j p b Q → Entropy (b := b) Q H →
    let y := ∫ x, x ∂Q
    let L := B.walls r j p b y
    ∀ skip : Finset (Fin L.length),
    let cost := ∫⁻ x, ∑ i ∈ skipᶜ, L.get i x ∂Q
    cost ≠ ⊤ →
    r.a.β*r.a.μ*X.card + H + (∫ x, r.smooth j p (b.placed p x) ∂Q) - cost.toReal +
      testReserve r j p X N (b.placed p y) skip.card ≤ recordLog r j p X b := by
  intro w
  filter_upwards [reserve w,geom_eventually w,bigB w,buffer_small w,
    proposition43 w,lemma42 w,static Rigid.charts w,Vib.analytic_range w]
    with a res hg hb buf vib book st small
  intro num val cold U hu j inp p X hx N net γ b Q H law ent y L skip cost finite
  obtain ⟨fe,sp,cmp⟩ := vib num val cold U hu j inp
  have enc := book num val cold U hu j sp
  have bound := piece_bound (γ := γ) sp (st num val cold U hu j inp sp) enc cmp cold.1.le res.low res.high
    hx Q H law ent skip finite
  have pay := price_fibre (r := D.run a U) val num cold res hg small.1
    (by change 101 ≤ a.B; omega) buf sp fe enc rfl hx net Q law skip.card
  unfold testReserve recordLog rareLog
  dsimp only [cost,L,y,b,γ]
  linarith only [bound,pay]

end Orient.Rec
