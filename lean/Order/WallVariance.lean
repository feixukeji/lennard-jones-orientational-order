import Order.WallDerivative
import Order.ScoreMoment
import Order.TestFamily

/-! The wall part of the force variance estimate in Appendix B.
Each test retains the exponential decay at its own scale. -/
noncomputable section
open LJ Real Finset MeasureTheory Filter
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

theorem wall_variance :
    ∃ B > 0, ∀ {b : Record} {p : Period} {y : b.Space} {l q c C t : ℝ} {F : b.Space → ℝ}
      {G : Net b p y l q} {m : ℕ} {I : Finset (TestIndex b m)} {a : Params} {n : ℕ},
      G.bounds false c C F → 0 < c → 0 < C → 0 < a.b → 0 < a.β →
      (∀ i ∈ I, G.chartAt (G.root i.1) (8*2^i.2.1.val)) →
      ∀ P : MassPath (G.lattice F a n I), 0 < t → ∀ D : TestIndex b m → Vec 4,
      let μ := probability (P.energy t)
      let f := G.wallScore a n I D
      let bill := ∑ i ∈ I, 2*wallPrice a c t B i*‖D i‖^2
      varianceCost μ f ≤ bill ∧ ∃ T : ForceTest (P.energy t) μ f, T.expense ≤ bill := by
  obtain ⟨B,hB,est⟩ := score_moment
  refine ⟨B,hB,?_⟩
  intro b p y l q c C t F G m I a n bound hc hC hb hβ ok P ht D μ f bill
  obtain ⟨sq,fee⟩ := est bound hc hC hb hβ ok P ht D
  obtain ⟨T,pay⟩ := test_of_gradient (P.regular ht) (G.score_smooth a n I D) sq
    (G.scoreCost_nn a n I D) fee (score_gradient bound hc hC P ht D)
  exact ⟨(T.variance brascampLieb (P.regular ht) (probability_gibbs (P.regular ht))).trans pay,
    T,pay⟩

end Orient.Vib.Pinned.Net
