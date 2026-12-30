import Order.MatchGraph

noncomputable section
open LJ Real Finset Filter MeasureTheory Topology
open scoped ENNReal Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

lemma convex_blank (r : Run) (j top : ℕ) (l : ℝ) (L : ℕ) :
    Concrete.convexEnergy r.a (r.zeroBit j) top l L =
      Concrete.convexEnergy r.a (r.U j) top l L := by
  funext u
  simp only [Concrete.convexEnergy,Concrete.smoothEnergy,remainder,phi_blank]

lemma reference_limit (a : Params) (U : Correction) (j : ℕ)
    (free : FreeEnergy (D.run a U) j) (sp : (D.run a U).Spaced j)
    (reg : Regular a.η (a.minL j) ((D.run a U).U j))
    (mar : Margin a ((D.run a U).spacing j)) :
    let r := D.run a U
    let l := r.spacing j
    ∀ ε > 0, ∀ᶠ L : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
      freeLog (regularBase a (r.U j) (a.topBit j) l k (M := L)) (startMass L)
        ≤ r.F j l - r.site (r.zeroBit j) l + ε := by
  intro r l ε he
  have limit := free.2.2.1 l ⟨r.tRef j,(sp.1 j le_rfl).1,rfl⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),
    limit.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos he)))] with L hL upper
  have eq : r.massLog j l L =
      freeLog (base (Concrete.convexEnergy a (r.U j) (a.topBit j) l L)) (startMass L) := by
    change Vib.mass r (r.zeroBit j) (a.topBit j) l L = _
    rw [mass_eq]
    exact congrArg (fun e => freeLog (base e) (startMass L)) (convex_blank r j (a.topBit j) l L)
  have inner : Tendsto (fun k => freeLog (regularBase a (r.U j) (a.topBit j) l k (M := L))
      (startMass L)) atTop (𝓝 (r.massLog j l L)) := by
    rw [eq]
    exact (regularization mar reg (a.topBit j) L).log_limit (base_weight mar reg (a.topBit j) L)
      (by unfold startMass; positivity)
  filter_upwards [inner.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos he)))] with k hk
  linarith only [hk,upper]

lemma graph_log_cost {C c : ℝ} {a : Params} {j : ℕ}
    (hc : 0 < c) (price : lowCost c ≤ a.C) (cold : a.Cold) (hm : 0 < a.M j)
    (extra : C ≤ a.C/8) (x : ℝ) (hx : 0 ≤ x) :
    C*x + lowCost c*(1+log (a.M j)) ≤ a.C/8*x + a.logErr j := by
  have logs := log_nonneg (show (1:ℝ) ≤ a.M j by exact_mod_cast hm)
  have := lowCost_pos hc
  have := cold.2.1
  refine add_le_add (mul_le_mul_of_nonneg_right extra hx) ?_
  unfold Params.logErr
  gcongr ?_ * ?_
  exact le_add_of_nonneg_right (div_nonneg cold.1.le (sq_nonneg _))

end Orient.Vib.Pinned.Net
