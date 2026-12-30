import Order.JoinForces
import Order.LocalSync
import Order.SpinMoments
import Order.FrameShift

/-! The two centred pressures after restoring the linear response of
all the walls. A smooth force may be split into a centred part, tested
by Brascamp–Lieb, and a part estimated directly by Young's inequality. -/
noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

set_option maxHeartbeats 1200000 in
theorem motion_pressure (w : Window) {c : ℝ} (hc : 0 < c) :
    ∃ B > 0, ∀ᶠ a in table w, ∀ r : Run, r.a = a → ∀ j,
      let l := r.spacing j
      0 < l → l ≤ 1 → 0 < a.b → 0 < a.β →
      ∀ {b : Record} {p : Period} {y : b.Space} {C t : ℝ} {F H : b.Space → ℝ}
      {G : Net b p y l a.analytic} {n : ℕ},
      let I := testsAt r j p b y
      l ≤ p.L → (b.placed p y).card = b.fixed+b.free → Buffered a p b y l →
      b.K.Nonempty → b.K = univ.image (fun i => p.wrap (b.pin i)) →
      G.bounds false c C F → G.bounds true c C H → 0 < C →
      ∀ P : MassPath (G.lattice F a n I), 0 < t →
      ∀ θ : G.Angles, ∀ J ⊆ I,
      let A := G.toFrames θ
      let μ := probability (P.energy t)
      Integrable (energyDelta A F H) μ ∧ Integrable (G.wallLinear A a n I) μ ∧
      ∀ (Q : MassPath (G.physicalEnergy H A a n (I \ J)))
        (g : ForceFamily (P.energy t) μ), (∀ v, g.penalty v = G.physicalCost A c t v) →
      ∀ loss, Integrable loss μ →
      (∀ z v, fderiv ℝ (energyDelta A F H) z v ≤ g.eval z v + g.penalty v/2 + loss z) →
      Q.logZ t - P.logZ t ≤
        (∫ z, energyDelta A F H z ∂μ) - (∫ z, G.wallLinear A a n I z ∂μ) +
          (∫ z, loss z ∂μ) + g.expense + B*(G.rotationCost θ + J.card) := by
  obtain ⟨W,hw,work⟩ := wall_motion w hc
  obtain ⟨V,hv,force⟩ := wall_forces w hc
  refine ⟨W+V,by positivity,?_⟩
  filter_upwards [work,force] with a wall fee
  intro r eq j l hl hi hb hβ b p y C t F H G n I low card ok pin fixed bf bh hC P ht θ J sub A μ
  have ie := energyDelta_integrable bf bh hc hC A P ht
  obtain ⟨ir,il,pay⟩ := wall r eq j hl hi hb hβ low card ok pin fixed bf hC P ht θ J sub
  refine ⟨ie,il,?_⟩
  intro Q g pen loss int bound
  obtain ⟨d,E,basis⟩ := G.physical_basis A hc ht
  obtain ⟨h,price,pen',eval⟩ := fee r eq j hl hi hb hβ low card ok pin fixed bf hC P ht θ J sub
    d E basis
  obtain ⟨u,expense,avg,add⟩ := join_forces g h
  have cost (v) : u.penalty v = G.physicalCost A c t v := by
    rw [avg,pen,pen']
    exact add_self_div_two _
  have tang := graph_tangent bf bh hc hC A sub P Q ht u cost loss (fun z v => by
    rw [add,eval,cost,← pen]
    linarith only [bound z v]) ((ie.add ir).add int)
  have ir' : Integrable (G.wallResponse A a n I J) μ := ir
  have isum : Integrable (fun z => energyDelta A F H z + G.wallResponse A a n I J z) μ :=
    ie.add ir'
  rw [integral_add isum int,integral_add ie ir',expense] at tang
  linarith only [tang,pay,price]

end Orient.Vib.Pinned.Net
