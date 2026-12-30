import Order.VoidGain
import Order.AnnularDeficit

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Rec
open Concrete Code

theorem ring_loss : Uniform D fun r B => ∀ j, r.Input j → ∀ p X, r.admissible j p X →
    ∀ N, Hierarchy p (step r j) (active r j p X) N →
    let γ := precision r.a
    let b := B.encode γ j p X
    ∀ Q, OnPiece B r γ j p b Q →
    let Y := b.placed p (∫ x, x ∂Q)
    ∑ u ∈ allRings r j p X N, ringLoss r j p X Y u ≤ lossAt r j p Y := by
  intro w
  filter_upwards [fibre_geometry w,large_R w,Vib.free_uniform w,Fibre.interior Rigid.charts w,
    Vib.analytic_range w,records w] with a geo large fe int analytic recs
  intro num v cold U hu j inp p X hx N net γ b Q law
  let r := D.run a U
  have sp := (fe num v cold U hu j inp).2
  obtain ⟨rel,sep,_⟩ := (geo num v cold U hu j sp γ p X hx).2 Q law
  obtain ⟨_,_,_,_,_,_,_,placed,_⟩ := recs num v cold U hu j sp γ p X hx
  exact void_gain (r := r) (b := b) hx large net v.2.2.2.2.2.2.2.2.1.le int.2.1 rel
    (pins ..) placed v.2.2.1 analytic.1 sep

lemma ring_small {a : Params} (cold : a.Cold) (res : Reserve a) :
    5*a.c₂*a.β ≤ a.β*a.geometryBound⁻¹/4 := by
  have h := cold.2.2.2.1
  have c := cold.2.2.2.2.1
  have g := res.geom
  have e : 12*a.c₂ ≤ (a.c₀ + 12*a.c₂*a.geometryBound)*a.geometryBound := by
    have h₁ := le_mul_of_one_le_right (show 0 ≤ 12*a.c₂ by positivity) g
    exact (h₁.trans (le_add_of_nonneg_left c.le)).trans
      (le_mul_of_one_le_right (by linarith only [h₁,c,h]) g)
  linarith only [mul_le_mul_of_nonneg_right (e.trans res.frac) cold.1.le,mul_pos h cold.1]

end Orient.Rec
