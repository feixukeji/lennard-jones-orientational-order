import Order.IntrinsicPath
import Order.IntrinsicChart
import Order.ContrastEnergy
import Orient.Couple

/-! Exponential wall moments for the centred intrinsic ensemble, uniform
in the graph, positive mass and regularization. -/
noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete FinVol

lemma deep_range (w : Window) : ∀ᶠ a in table w, 1024 ≤ a.deepFactor := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  filter_upwards [knobs_large (by decide : 6 < 26) 1024] with f hf
  exact .of_forall fun _ _ _ => hf.le

namespace Net
variable {b : Record} {p : Period} {y : b.Space} {r : Run} {j : ℕ}

lemma wall_chart (G : Net b p y (r.spacing j) r.a.analytic)
    (hl : 0 < r.spacing j) (hq : r.a.analytic ≤ 1/100) (tc : TightCoverage r.a.analytic)
    (fixed : b.K = univ.image (fun i => p.wrap (b.pin i))) (pin : b.K.Nonempty)
    (ge : 1024 ≤ r.a.deepFactor) {i : TestIndex b (r.a.topBit j)}
    (hi : i ∈ testsAt r j p b y) : G.chartAt (G.root i.1) (8*2^i.2.1.val) := by
  apply G.chart_of_depth hl hq tc fixed pin (one_le_pow₀ (by decide))
  intro z hz
  refine le_trans ?_ ((mem_filter.mp hi).2.2 z hz)
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ge (by positivity)) hl.le

theorem wall_strength {k : ℕ} (hk : k ≠ 0) :
    ∃ M > 0, ∀ {b : Record} {p : Period} {y : b.Space} {r : Run} {j : ℕ}
      {c C t : ℝ} {F : b.Space → ℝ} {G : Net b p y (r.spacing j) r.a.analytic} {n : ℕ},
      G.bounds false c C F → 0 < c → 0 < C → 0 < r.a.b → 0 < r.a.β →
      0 < r.spacing j → r.a.analytic ≤ 1/100 → TightCoverage r.a.analytic →
      b.K = univ.image (fun i => p.wrap (b.pin i)) → b.K.Nonempty → 1024 ≤ r.a.deepFactor →
      ∀ P : MassPath (G.lattice F r.a n (testsAt r j p b y)), 0 < t →
      ∀ i ∈ testsAt r j p b y,
        Cpl.Budget (probability (P.energy t))
          (fun x => Radial.strength (Radial.join n) ‖G.operator r.a i x‖ ^ k)
          (M*exp (-(c*r.a.b^2/18432)*r.a.β*2^i.2.1.val)) := by
  obtain ⟨M,hM,H⟩ := intrinsic_moment midpointTransport brascampLieb hk
  refine ⟨M,hM,?_⟩
  intro b p y r j c C t F G n h hc hC hb hβ hl hq tc fixed pin ge P ht i hi
  have chart := G.wall_chart hl hq tc fixed pin ge hi
  let d := 64/(r.a.b^2*r.a.β*2^i.2.1.val)/c
  have dp : 0 < d := by unfold d; positivity
  have eq : -(c*r.a.b^2/18432)*r.a.β*2^i.2.1.val = -1/(288*d) := by
    unfold d
    field_simp
    ring
  rw [eq]
  exact H h hc hC P ht i hi d dp.le fun v =>
    (G.contrast_dual hb hβ false chart i.2.2 v).trans_eq (by unfold d; field_simp)

end Net
end Orient.Vib.Pinned
