import Order.GuardDrift
import Order.GuardFamily
import Order.GuardPrice

/-! The contribution of all correction lists to the force estimate
and the first-order expansion in Appendix C. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

set_option maxHeartbeats 1600000 in
theorem correction_motion (w : Window) {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ {b : Record} {p : Period} {y : b.Space}
      {l L C t : ℝ} {U : Correction} (G : Net b p y l a.analytic),
      Margin a (l/2) → Regular a.η L U → PlaneNorm a.η U a.normBudget →
      l ≤ 1 → l ≤ p.L → Buffered a p b y l → (b.placed p y).card = b.fixed+b.free →
      b.K = univ.image (fun j => p.wrap (b.pin j)) → b.K.Nonempty →
      ∀ {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)},
      G.bounds false c C F → 0 < C → ∀ P : MassPath (G.lattice F a n I), 0 < t →
      ∀ (θ : G.Angles) (N : ℕ),
      let A := G.toFrames θ
      let μ := probability (P.energy t)
      let Δ := energyDelta A (G.lists false a U N) (G.lists true a U N)
      Integrable Δ μ ∧ Integrable (G.driftTotal a U θ N) μ ∧ Differentiable ℝ Δ ∧
      ∃ (g : ForceFamily (P.energy t) μ) (loss : InputVec b → ℝ),
        (∀ v, g.penalty v = G.physicalCost A c t v) ∧ Integrable loss μ ∧
        (∀ z v, fderiv ℝ Δ z v ≤ g.eval z v + g.penalty v/8 + loss z) ∧
        g.expense + (∫ z, loss z ∂μ) +
          |(∫ z, Δ z ∂μ) + (∫ z, G.driftTotal a U θ N z ∂μ)/6| ≤ K*G.rotationCost θ := by
  obtain ⟨V,hv,family⟩ := guard_family w hc
  obtain ⟨X,hx,first⟩ := motion_series (radius_five w) 1
  obtain ⟨Y,hy,second⟩ := motion_series (radius_five w) 2
  let α := 384*X*(2/c)
  let W := 32*momentFactor c*Y
  have ap : 0 < α := by unfold α; positivity
  have mf : 0 < momentFactor c := by
    have := MaxLinear.planeCost_pos 1
    have := pointConstant_pos
    unfold momentFactor
    positivity
  have wp : 0 < W := by unfold W; positivity
  refine ⟨V+(2*α+1)*W,by positivity,?_⟩
  filter_upwards [family,guard_work w,drift_integrable w,Block.trace_table w 0 0,
    analytic_range w,tight_range w,chart_buffer w] with a fam work integrable table small tc buf
  intro b p y l L C t U G mar reg norm hi low ok card fixed pin F n m I bound hC P ht θ N A μ Δ
  have hl : 0 < l := by linarith only [mar.eta,mar.gap]
  have rad := table.2.2.1
  have hb : 5 ≤ listRadius a := rad.symm ▸ radius_five w
  let M := G.motionTotal θ (listRadius a) N
  have nn := G.rotationCost_nn θ
  have pay : Budget μ M (W*G.rotationCost θ) := by
    have fee := G.total_moment hl hi low small.1 tc buf ok card pin fixed θ bound hc hC P ht hb N
    refine fee.mono ?_
    rw [rad]
    exact (mul_le_mul_of_nonneg_left (second N)
      (by positivity : 0 ≤ 32*momentFactor c*G.rotationCost θ)).trans_eq (by unfold W; ring)
  obtain ⟨id,ich⟩ := integrable G mar reg norm hb fixed θ N μ (probability_gibbs (P.regular ht)).1 pay.1
  obtain ⟨sm,tail⟩ := work G mar reg norm hb fixed θ N
  obtain ⟨f,eq⟩ := G.change_affine mar reg hb small.1 tc fixed θ N
  obtain ⟨ie,price⟩ := price_expectation f eq P ht ich id pay (fun x => (tail x).1)
  have df : Differentiable ℝ Δ := by
    rw [show Δ = _ from funext eq]
    exact ((sm.neg.div_const _).add f.contDiff).differentiable (by norm_num)
  obtain ⟨g,cost,pen,eval⟩ := fam G mar reg norm hi low ok card fixed pin bound hC P ht θ N f
  have loss := pay.mul (by positivity : 0 ≤ 2*α)
  refine ⟨ie,id,df,g,_,pen,loss.1,fun z v => ?_,?_⟩
  · have read := G.read_total hl small.1 tc fixed pin hb N true (axesBack A v)
    have base : seriesSum (listRadius a) 1 N ≤ X := by rw [rad]; exact first N
    have grad := G.gradient_nn true (axesBack A v)
    have comp : G.readTotal true (listRadius a) N (axesBack A v) ≤
        α * G.physicalCost A c t v := by
      refine read.trans ?_
      exact (mul_le_mul (mul_le_mul_of_nonneg_left base (by norm_num : (0:ℝ) ≤ 384))
        (G.cost_gradient A hc ht v) grad (by positivity)).trans_eq (by unfold α; ring)
    have en : 0 ≤ M z := G.motionTotal_nn ..
    have force := ((tail z).2 v).trans (mul_le_mul_of_nonneg_left comp en)
    rw [eval,pen,mul_assoc (2:ℝ) α]
    apply price_gradient sm f eq z v (G.cost_positive A hc ht v) (mul_nonneg ap.le en)
    exact force.trans_eq (by change M z * _ = _; ring)
  have bill := loss.2
  linarith only [bill,price,cost,mul_nonneg wp.le nn]

end Orient.Vib.Pinned.Net
