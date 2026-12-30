import Order.VolumeCompareFinish

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Volume
open Concrete Thin

theorem compare_volumes {a : Params} {U : Correction} {j : ℕ}
    (n : Numeric a) (v : a.Valid) (c : a.Cold) (hu : a.Thin U)
    (hi : (run a U).Input j) (lo : a.minL j ≤ a.radius j)
    (strong : ∀ p : Period, a.radius j ≤ p.L → strongFlow (run a U) j p)
    (source : volumeSource (run a U) j) :
    let r := run a U
    ∀ t ∈ Icc (0:ℝ) 1,
      InsertComparison a.η (a.radius j) (r.flow j t) ∧
      FirstComparison a.η (a.radius j) (r.flow j t)
        ((1+r.vol j)*Real.exp (slope r j)-1) := by
  intro r
  have start : small r.a.η (r.a.minL j) (r.vol j) (r.flow j 0) := by
    rw [show r.flow j 0 = r.U j from (endpoints_flow a U j).1]
    exact hi.1 j le_rfl
  have vb : 0 ≤ r.vol j := (budget_le v.2.2.2.2.2.2.2.2.2.2.1 j).1
  have sn : 0 ≤ slope r j := by
    have hc : 0 < r.a.C := c.2.1
    have hb : 0 < r.a.β := c.1
    have dn : 0 ≤ r.a.δ j := by unfold Params.δ Params.polynomial; positivity
    unfold slope
    positivity
  have big : 1 < a.B := lt_of_lt_of_le (by decide : 1 < 4) n.base
  intro t ht
  have result : Compare.Estimate a.η (a.radius j) (r.flow j t)
      ((1+r.vol j)*Real.exp (slope r j)-1) := by
    refine Compare.uncut hu big fun d hp hq => ?_
    exact Compare.evolve hp hq strong source vb sn
      (Compare.initial start (lo.trans hp) (lo.trans hq)) t ht
  exact ⟨result.insertion, result.first⟩

end Orient.Evo.Volume
