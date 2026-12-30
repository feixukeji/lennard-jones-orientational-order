import Orient.Rec.Fibre.Budget
import Orient.Rec.Fibre.Pieces
import Orient.Rigid

/-! The Borel partition and the geometry and energy charges in Lemma 4.2.
The charges hold after arbitrary further conditioning of the record. -/
noncomputable section
open LJ MeasureTheory Filter
namespace Orient.Rec
open Concrete Code

theorem measurable_pieces : Uniform D fun r B => ∀ j, r.Spaced j →
    ∀ γ p, B.measurablePieces r γ j p :=
  Fibre.measurable Rigid.charts

theorem fibre_geometry : Uniform D fun r B => ∀ j, r.Spaced j →
    ∀ γ p X, r.admissible j p X →
    let b := B.encode γ j p X
    let d := failed p (r.spacing j) (r.a.tol j) X
    (∀ x ∈ B.piece r γ j p b, b.rel p r.a.ε b.lift x) ∧
    ∀ Q, OnPiece B r γ j p b Q →
      let y := ∫ x, x ∂Q
      let Y := b.placed p y
      let E := deviation p (r.spacing j) r.a.analytic Y
      let n := failed p (r.spacing j) r.a.analytic Y
      b.rel p r.a.ε b.lift y ∧ separated p r.a.η Y ∧ Y.card = X.card ∧
      DeepWalls B r γ j p b y ∧
      (∀ i, ∀ x ∈ Y, sepDist p x.1 (y i) ≤ r.a.buffer * r.spacing j →
         Good (r.spacing j) r.a.analytic (support p Y) x.1) ∧
      b.fixed ≤ r.a.geometryBound*b.W d ∧ b.W d ≤ r.a.geometryBound*b.Wplus d ∧
      b.Wplus d ≤ r.a.geometryBound*(E+n) ∧
      b.depth p (r.spacing j) y ≤ r.a.geometryBound*(b.fixed+b.occupied p (r.a.M j)) := by
  intro w
  filter_upwards [records w,Fibre.relative Rigid.charts w,Fibre.walls_uniform Rigid.charts w,
    Fibre.local_charges rigidity Rigid.charts w,geom_eventually w] with a recs rel walls loc hg
  intro ha v c U hu j sp γ p X hx b d
  have h := rel ha v c U hu j sp γ p X hx
  refine ⟨h,?_⟩
  intro Q hQ y Y E n
  have : IsProbabilityMeasure Q := hQ.1
  have m := Record.rel_mean hQ.2.1 (hQ.2.2.mono h)
  obtain ⟨_,_,_,_,_,_,_,_,_,k,z,_,g⟩ := recs ha v c U hu j sp γ p X hx
  obtain ⟨sep,card,stars,f,depth⟩ := g _ m
  refine ⟨m,sep,card,walls ha v c U hu j sp γ p X hx h Q hQ,stars,k,z,?_,depth⟩
  have charge := loc ha v c U hu j sp γ p X hx Q hQ
  have h₀ : 0 ≤ a.geometryBound := (show 0 ≤ geom a from sq_nonneg _).trans hg
  have le := selections_charge (r := D.run a U) hx h₀ Y charge
  change (d:ℝ) + _ ≤ _
  exact (add_le_add f le).trans_eq (by dsimp only [E,n,Y,y]; ring)

end Orient.Rec
